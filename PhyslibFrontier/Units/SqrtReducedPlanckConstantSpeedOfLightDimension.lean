/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Units.Basic
public import Physlib.Units.LTMCTDimensionBase

/-!
# The dimension `√(Constants.ℏ * c)`

The dimension of `√(Constants.ℏ * c)` as a building block for field dimensions.

## i. Overview

With the reduced Planck constant `Constants.ℏ` and the speed of light `c` kept, `Constants.ℏ * c`
has base dimension `M L³ T⁻²`. The square root `√(Constants.ℏ * c)` therefore has dimension
`(M𝓭 * L𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ^ (1 / 2 : ℚ)`, named
`Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension`.

This dimension is the building block of field dimensions. The Lagrangian density has dimension
energy per volume, `M L⁻¹ T⁻²`, so the kinetic term `|∂Φ|²` of a field `Φ` requires
`[Φ]² L⁻² = M L⁻¹ T⁻²` and hence `[Φ] = √(Constants.ℏ * c) / L`.

## ii. Key results

- `Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension` : the dimension
  `√(Constants.ℏ * c)`, where `Constants.ℏ` is the reduced Planck constant and `c` is the speed of
  light.

## iii. Table of contents

- A. The dimension of the square root of the reduced Planck constant times the speed of light

## iv. References

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

/-!

## A. The dimension of the square root of the reduced Planck constant times the speed of light

-/

namespace Dimension

/-- The dimension of `√(Constants.ℏ * c)`, where `Constants.ℏ` is the reduced Planck constant and
  `c` is the speed of light. The product `Constants.ℏ * c` has base dimension `M L³ T⁻²`, so this
  dimension is `(M𝓭 * L𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ^ (1 / 2 : ℚ)`. It is the building block of
  the dimension `√(Constants.ℏ * c) / L` of a field `Φ` whose kinetic term `|∂Φ|²` has the
  energy-density dimension `M L⁻¹ T⁻²`. -/
abbrev sqrtReducedPlanckConstantSpeedOfLightDimension : Dimension LTMCTDimensionBase :=
  ((M𝓭 * L𝓭 * L𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹) ^ (1 / 2 : ℚ))

end Dimension
