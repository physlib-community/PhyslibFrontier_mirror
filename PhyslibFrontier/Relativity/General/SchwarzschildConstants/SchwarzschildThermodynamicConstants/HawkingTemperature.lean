/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.SchwarzschildThermodynamicConstants.Basic
/-!

# Hawking temperature of a Schwarzschild black hole

## i. Overview

The temperature measured at infinity varies inversely with the black hole mass.

## ii. Key results

- `SchwarzschildThermodynamicConstants.hawkingTemperature_pos`

## iii. Table of contents

- A. Hawking temperature

## iv. References

* Robert M. Wald, The Thermodynamics of Black Holes, equation (10),
  https://arxiv.org/pdf/gr-qc/9912119#page=11. [ref: wald2001_black_holes]
* P. K. Townsend, Black Holes, problem 5 on page 142, Schwarzschild temperature in Planck units,
  https://arxiv.org/pdf/gr-qc/9707012#page=142. [ref: townsend1997_black_holes]

-/

@[expose] public section

open Real

namespace SchwarzschildThermodynamicConstants

variable (B : SchwarzschildThermodynamicConstants)

/-!

## A. Hawking temperature

-/

/-- The Hawking temperature measured at infinity for a Schwarzschild black hole
of positive mass `M`. -/
noncomputable def hawkingTemperature (M : ℝ) : ℝ :=
  B.reducedPlanckConstant * (B.speedOfLight : ℝ) ^ 3 /
    (8 * π * B.gravitationalConstant * M * (B.boltzmannConstant : ℝ))

lemma hawkingTemperature_def (M : ℝ) :
    B.hawkingTemperature M = B.reducedPlanckConstant * (B.speedOfLight : ℝ) ^ 3 /
      (8 * π * B.gravitationalConstant * M * (B.boltzmannConstant : ℝ)) := rfl

lemma hawkingTemperature_pos {M : ℝ} (hM : 0 < M) : 0 < B.hawkingTemperature M := by
  rw [hawkingTemperature_def]
  have := B.gravitationalConstant_pos
  have := B.reducedPlanckConstant_pos
  have := B.speedOfLight.val_pos
  have := B.boltzmannConstant.val_pos
  positivity

end SchwarzschildThermodynamicConstants
