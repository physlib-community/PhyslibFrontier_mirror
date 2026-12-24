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

* Wikipedia contributors, Scalar field theory, section Scale invariance. In four spacetime
  dimensions the quartic coupling is dimensionless in natural units. With `Constants.ℏ` and `c`
  kept, this gives the dimension `(Constants.ℏ * c)⁻¹`.
  <https://en.wikipedia.org/wiki/Scalar_field_theory#Scale_invariance>.
  [ref: wikipedia_scalar_field_theory]
* Brodsky and Hoyer, The ℏ expansion in quantum field theory, section II, the text after
  equation (3). It gives the dimension of a scalar field with Planck's constant kept. The
  dimension of the quartic coupling follows from it.
  <https://ar5iv.labs.arxiv.org/html/1009.2313#S2.E3>. [ref: brodsky_hoyer_2011]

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
