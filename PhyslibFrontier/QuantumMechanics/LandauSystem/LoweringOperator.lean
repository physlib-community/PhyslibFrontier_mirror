/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.KineticMomentum
public import PhyslibFrontier.QuantumMechanics.LandauSystem.MomentumScale
/-!

# Cyclotron lowering operator of a planar charged particle

## i. Overview

For positive charge times magnetic field, the sum of the horizontal kinetic momentum
and `I` times the vertical kinetic momentum lowers the cyclotron excitation.
The opposite sign raises it. This sign convention is reversed from Tong's treatment
of an electron in a positive field.

## ii. Key results

- `LandauSystem.loweringOperator` lowers the cyclotron excitation.

## iii. Table of contents

- A. Lowering operator on Schwartz wavefunctions

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, ladder operators following (1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Complex
open scoped SchwartzMap

variable (S : LandauSystem)

/-!

## A. Lowering operator on Schwartz wavefunctions

-/

/-- Cyclotron lowering operator for positive charge times magnetic field. -/
def loweringOperator : 𝓢(Space 2, ℂ) →L[ℂ] 𝓢(Space 2, ℂ) :=
  (S.momentumScale : ℂ)⁻¹ • (S.kineticMomentum 0 + I • S.kineticMomentum 1)

end QuantumMechanics.LandauSystem
