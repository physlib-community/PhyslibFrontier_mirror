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
# Dimension of the quartic coupling

The dimension of the quartic coupling of the Higgs potential.

## i. Overview

The Lagrangian density has dimension energy per volume, `M L⁻¹ T⁻²`. The Higgs field has
dimension `√(Constants.ℏ * c) / L`, where `Constants.ℏ` is the reduced Planck constant and `c` is
the speed of light. The quartic term `λ |Φ|⁴` must have the energy-density dimension. Therefore
`λ` has dimension `(Constants.ℏ * c)⁻¹`, named
`StandardModel.HiggsField.Potential.quarticCouplingDimension`.

## ii. Key results

- `StandardModel.HiggsField.Potential.quarticCouplingDimension` : the dimension
  `(Constants.ℏ * c)⁻¹` of the quartic coupling.

## iii. Table of contents

- A. The quartic coupling dimension

## iv. References

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

namespace StandardModel

namespace HiggsField

namespace Potential

/-!

## A. The quartic coupling dimension

-/

/-- The dimension `(Constants.ℏ * c)⁻¹` of the quartic coupling `λ` of the Higgs potential. It
  follows because `λ |Φ|⁴` must have the energy-density dimension `M L⁻¹ T⁻²` of the Lagrangian
  density, with `[Φ] = √(Constants.ℏ * c) / L` for the Higgs field `Φ`. -/
abbrev quarticCouplingDimension : Dimension LTMCTDimensionBase :=
  (Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension *
    Dimension.sqrtReducedPlanckConstantSpeedOfLightDimension)⁻¹

end Potential

end HiggsField

end StandardModel
