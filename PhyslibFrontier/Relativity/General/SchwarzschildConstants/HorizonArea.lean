/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.Basic
/-!

# Schwarzschild horizon area

## i. Overview

The horizon radius is proportional to the mass of a Schwarzschild black hole.
Its spherical horizon therefore has area proportional to the square of the mass.

## ii. Key results

- `SchwarzschildConstants.horizonArea` : horizon area as a function of mass.

## iii. Table of contents

- A. Horizon area

## iv. References

* P. K. Townsend, Black Holes, mass–area relation before equation (6.86) in geometrized units,
  https://arxiv.org/pdf/gr-qc/9707012#page=117. [ref: townsend1997_black_holes]

-/

@[expose] public section

open Real

namespace SchwarzschildConstants

variable (B : SchwarzschildConstants)

/-!

## A. Horizon area

-/

/-- The horizon area of a Schwarzschild black hole of mass `M`. -/
noncomputable def horizonArea (M : ℝ) : ℝ :=
  16 * π * B.gravitationalConstant ^ 2 * M ^ 2 / (B.speedOfLight : ℝ) ^ 4

/-- The Schwarzschild horizon area scales with the square of the mass. -/
lemma horizonArea_def (M : ℝ) :
    B.horizonArea M = 16 * π * B.gravitationalConstant ^ 2 * M ^ 2 /
      (B.speedOfLight : ℝ) ^ 4 := rfl

/-- A Schwarzschild black hole of positive mass has positive horizon area. -/
lemma horizonArea_pos {M : ℝ} (hM : 0 < M) : 0 < B.horizonArea M := by
  rw [horizonArea_def]
  have := B.gravitationalConstant_pos
  have := B.speedOfLight.val_pos
  positivity

end SchwarzschildConstants
