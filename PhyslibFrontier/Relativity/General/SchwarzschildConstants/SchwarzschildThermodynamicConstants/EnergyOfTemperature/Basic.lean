/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.Energy
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.SchwarzschildThermodynamicConstants.HawkingTemperature
import Mathlib.Analysis.Calculus.Deriv.Inv
/-!

# Energy as a function of temperature of a Schwarzschild black hole

## i. Overview

Eliminating the mass between the rest energy and the Hawking temperature gives
an energy inversely proportional to temperature. A Schwarzschild black hole
therefore gets hotter as it loses energy.

## ii. Key results

- `SchwarzschildThermodynamicConstants.energyOfTemperature_hawkingTemperature`
- `SchwarzschildThermodynamicConstants.hasDerivAt_energyOfTemperature`

## iii. Table of contents

- A. Energy as a function of temperature

## iv. References

* P. K. Townsend, Black Holes, problem 5 on page 142, Schwarzschild temperature in Planck units,
  https://arxiv.org/pdf/gr-qc/9707012#page=142. [ref: townsend1997_black_holes]
  We take the Hawking temperature formula as input and restore the physical constants.
  The rest energy is the mass times the square of the speed of light.
  Combining these relations gives the energy as a function of temperature,
  which we differentiate to obtain the heat capacity.

-/

@[expose] public section

open Real

namespace SchwarzschildThermodynamicConstants

variable (B : SchwarzschildThermodynamicConstants)

/-!

## A. Energy as a function of temperature

-/

/-- The rest energy of a Schwarzschild black hole at positive Hawking temperature `T`. -/
noncomputable def energyOfTemperature (T : ℝ) : ℝ :=
  B.reducedPlanckConstant * (B.speedOfLight : ℝ) ^ 5 /
    (8 * π * B.gravitationalConstant * (B.boltzmannConstant : ℝ)) * T⁻¹

lemma energyOfTemperature_def (T : ℝ) :
    B.energyOfTemperature T = B.reducedPlanckConstant * (B.speedOfLight : ℝ) ^ 5 /
      (8 * π * B.gravitationalConstant * (B.boltzmannConstant : ℝ)) * T⁻¹ := rfl

/-- For a positive-mass Schwarzschild black hole, the energy inferred from the Hawking
temperature equals the rest energy. -/
lemma energyOfTemperature_hawkingTemperature {M : ℝ} (hM : 0 < M) :
    B.energyOfTemperature (B.hawkingTemperature M) = B.energy M := by
  rw [energyOfTemperature_def, hawkingTemperature_def, SchwarzschildConstants.energy_def]
  field_simp [B.gravitationalConstant_pos.ne', B.speedOfLight.val_pos.ne',
    B.reducedPlanckConstant_pos.ne', B.boltzmannConstant.val_pos.ne', pi_pos.ne']

/-- For a Schwarzschild black hole of positive mass `M`, the rest energy decreases with
Hawking temperature at a rate proportional to `M ^ 2`. -/
lemma hasDerivAt_energyOfTemperature {M : ℝ} (hM : 0 < M) :
    HasDerivAt B.energyOfTemperature
      (-(8 * π * B.gravitationalConstant * M ^ 2 * (B.boltzmannConstant : ℝ) /
        (B.reducedPlanckConstant * (B.speedOfLight : ℝ)))) (B.hawkingTemperature M) := by
  rw [show B.energyOfTemperature = _ from funext B.energyOfTemperature_def]
  convert (((hasDerivAt_id' (B.hawkingTemperature M)).inv
    (B.hawkingTemperature_pos hM).ne').const_mul
      (B.reducedPlanckConstant * (B.speedOfLight : ℝ) ^ 5 /
        (8 * π * B.gravitationalConstant * (B.boltzmannConstant : ℝ)))) using 1
  rw [hawkingTemperature_def]
  field_simp [B.gravitationalConstant_pos.ne', B.speedOfLight.val_pos.ne',
    B.reducedPlanckConstant_pos.ne', B.boltzmannConstant.val_pos.ne', pi_pos.ne']

end SchwarzschildThermodynamicConstants
