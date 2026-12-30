/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.SpecificCases.PowerLaw
/-!

# Fluid density in a power-law universe

## i. Overview

For a flat universe with scale factor proportional to `t.val ^ n`, the first Friedmann equation
fixes the density independently of the pressure parameter `w`. For dust (`n = 2 / 3`, `w = 0`),
the scaled density gives the gravitational coefficient in the linear growth equation.

## ii. Key results

- `CosmicFluid.four_pi_mul_mul_ρ_powerLaw` : the density scaled by `4 * Real.pi * G`.

## iii. Table of contents

- A. Mean fluid density

## iv. References

* A. Einstein and W. de Sitter, On the relation between the expansion and the mean density of the
  universe, equations (1)–(2). <https://doi.org/10.1073/pnas.18.3.213>. [ref: einstein_de_sitter_1932]

-/

@[expose] public section

namespace Cosmology.CosmicFluid

/-!

## A. Mean fluid density

-/

/-- The density of a power-law cosmic fluid scales with the square of the expansion exponent
and the inverse square of cosmic time.
At zero cosmic time Lean assigns zero to both sides by convention. -/
lemma four_pi_mul_mul_ρ_powerLaw {G : ℝ} (c : SpeedOfLight) (hG : G ≠ 0) (n w : ℝ) (t : Time) :
    4 * Real.pi * G * (CosmicFluid.powerLaw n w G c).ρ t = 3 * n ^ 2 / (2 * t.val ^ 2) := by
  simp only [CosmicFluid.powerLaw]
  rw [← div_div, ← div_div _ 2, ← mul_div_assoc]
  congr 1
  field_simp
  ring

end Cosmology.CosmicFluid
