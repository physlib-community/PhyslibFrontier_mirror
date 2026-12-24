/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Dimension
public import Physlib.Units.Basic
public import Physlib.Units.LTMCTDimensionBase

/-!
# Dimension of the squared mass parameter

The dimension of the squared mass parameter of the Higgs potential.

## i. Overview

The Lagrangian density has dimension energy per volume, `M L⁻¹ T⁻²`. The Higgs field has
dimension `√(Constants.ℏ * c) / L`, where `Constants.ℏ` is the reduced Planck constant and `c` is
the speed of light. The mass term `μ² |Φ|²` must have the energy-density dimension. Therefore
`μ²` has dimension `L⁻²`, named
`StandardModel.HiggsField.Potential.squaredMassParameterDimension`. With `Constants.ℏ` and `c`
kept, `μ` is an inverse length: `μ = m c / Constants.ℏ` for a mass `m`.

## ii. Key results

- `StandardModel.HiggsField.Potential.squaredMassParameterDimension` : the dimension `L⁻²` of the
  squared mass parameter.

## iii. Table of contents

- A. The squared mass parameter dimension

## iv. References

* Brodsky and Hoyer, The ℏ expansion in quantum field theory, section II, equations (3) and (7).
  They keep Planck's constant and set `c = 1`. The mass term of a scalar field then contains the
  mass divided by Planck's constant. This ratio has the dimension of a wavenumber.
  <https://ar5iv.labs.arxiv.org/html/1009.2313#S2.E7>. [ref: brodsky_hoyer_2011]

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

namespace StandardModel

namespace HiggsField

namespace Potential

/-!

## A. The squared mass parameter dimension

-/

/-- The dimension `L⁻²` of the squared mass parameter `μ²` of the Higgs potential. With
  `Constants.ℏ` and `c` kept, `μ` is an inverse length: `μ = m c / Constants.ℏ` for a mass `m`.
  It follows because `μ² |Φ|²` must have the energy-density dimension `M L⁻¹ T⁻²` of the
  Lagrangian density, with `[Φ] = √(Constants.ℏ * c) / L` for the Higgs field `Φ`. -/
abbrev squaredMassParameterDimension : Dimension LTMCTDimensionBase :=
  L𝓭⁻¹ * L𝓭⁻¹

end Potential

end HiggsField

end StandardModel
