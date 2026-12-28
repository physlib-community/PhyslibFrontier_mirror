/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.SchwarzschildThermodynamicConstants.EnergyOfTemperature.Basic
/-!

# Heat capacity of a Schwarzschild black hole

## i. Overview

Differentiating the rest energy with respect to the Hawking temperature gives the heat
capacity of a Schwarzschild black hole. For positive mass the heat capacity is negative,
so the black hole heats up as it loses energy.

## ii. Key results

- `SchwarzschildThermodynamicConstants.heatCapacity_eq`
- `SchwarzschildThermodynamicConstants.heatCapacity_neg`

## iii. Table of contents

- A. Heat capacity

## iv. References

* R. M. Wald, The Thermodynamics of Black Holes, page 27, footnote 10, on the negative
  heat capacity of a Schwarzschild black hole,
  https://arxiv.org/pdf/gr-qc/9912119#page=27. [ref: wald2001_black_holes]

-/

@[expose] public section

open Real

namespace SchwarzschildThermodynamicConstants

variable (B : SchwarzschildThermodynamicConstants)

/-!

## A. Heat capacity

-/

/-- The heat capacity of a Schwarzschild black hole of mass `M`. -/
noncomputable def heatCapacity (M : ℝ) : ℝ :=
  deriv B.energyOfTemperature (B.hawkingTemperature M)

lemma heatCapacity_eq {M : ℝ} (hM : 0 < M) :
    B.heatCapacity M = -(8 * π * B.gravitationalConstant * M ^ 2 * (B.boltzmannConstant : ℝ) /
      (B.reducedPlanckConstant * (B.speedOfLight : ℝ))) :=
  (B.hasDerivAt_energyOfTemperature hM).deriv

/-- Every positive-mass Schwarzschild black hole has negative heat capacity. -/
lemma heatCapacity_neg {M : ℝ} (hM : 0 < M) : B.heatCapacity M < 0 := by
  rw [heatCapacity_eq B hM, neg_lt_zero]
  have := B.gravitationalConstant_pos
  have := B.reducedPlanckConstant_pos
  have := B.speedOfLight.val_pos
  have := B.boltzmannConstant.val_pos
  positivity

end SchwarzschildThermodynamicConstants
