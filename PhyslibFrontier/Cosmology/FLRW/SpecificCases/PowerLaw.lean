/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Cosmology.FLRW.SpecificCases.PowerLaw
/-!

# Matter density in a power-law universe

## i. Overview

For a flat universe filled with dust, the scale factor grows as the two-thirds power of
cosmic time. We express the mean density in the combination that drives linear growth.

## ii. Key results

- `CosmicFluid.four_pi_mul_mul_ρ_powerLaw` : the gravitational source coefficient for dust.

## iii. Table of contents

- A. Mean matter density

## iv. References

* A. Einstein and W. de Sitter, On the relation between the expansion and the mean density of the
  universe, equations (1)–(2). <https://doi.org/10.1073/pnas.18.3.213>. [ref: einstein_de_sitter_1932]

-/

@[expose] public section

namespace Cosmology.CosmicFluid

/-!

## A. Mean matter density

-/

/-- In the Einstein-de Sitter universe the mean matter density falls as the inverse square
of cosmic time. -/
lemma four_pi_mul_mul_ρ_powerLaw {G : ℝ} {t : Time} (c : SpeedOfLight)
    (hG : 0 < G) (ht : 0 < t.val) :
    4 * Real.pi * G * (CosmicFluid.powerLaw (2 / 3) 0 G c).ρ t = 2 / (3 * t.val ^ 2) := by
  simp only [CosmicFluid.powerLaw]
  field_simp
  ring

end Cosmology.CosmicFluid
