/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Units.Basic
public import Physlib.Units.LTMCTDimensionBase
public import PhyslibFrontier.Units.SqrtReducedPlanckConstantSpeedOfLightDimension

/-!
# Dimension of the Higgs field

The dimension of the Higgs doublet and the vacuum expectation value.

## i. Overview

Here `Constants.ℏ` is the reduced Planck constant and `c` is the speed of light. The Lagrangian
density has dimension energy per volume, `M L⁻¹ T⁻²`. The kinetic term `|∂Φ|²` of the Higgs
doublet `Φ` therefore requires `[Φ]² L⁻² = M L⁻¹ T⁻²`. Thus `[Φ] = √(Constants.ℏ * c) / L`. This
is the dimension named `StandardModel.HiggsField.dimension`, built from
`Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension` in
`PhyslibFrontier/Units/SqrtReducedPlanckConstantSpeedOfLightDimension.lean`.

## ii. Key results

- `StandardModel.HiggsField.dimension` : the dimension `√(Constants.ℏ * c) / L` of the Higgs
  doublet and the vacuum expectation value.

## iii. Table of contents

- A. The dimension of the Higgs field

## iv. References

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

namespace StandardModel

namespace HiggsField

/-!

## A. The dimension of the Higgs field

-/

/-- The dimension `√(Constants.ℏ * c) / L` of the Higgs doublet `Φ` and the vacuum expectation
  value. Here `Constants.ℏ` is the reduced Planck constant and `c` is the speed of light. The
  Lagrangian density has dimension `M L⁻¹ T⁻²`. The kinetic term `|∂Φ|²` must match it, so
  `[Φ]² L⁻² = M L⁻¹ T⁻²`. -/
abbrev dimension : Dimension LTMCTDimensionBase :=
  Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension * L𝓭⁻¹

end HiggsField

end StandardModel
