/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
public import Physlib.Electromagnetism.Kinematics.ElectricField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.Basic
/-!

# The first London equation

## i. Overview

The London brothers described the electromagnetic behaviour of a superconductor with two equations
for the supercurrent density `J`. The first is `Λ ∂J/∂t = E`, where `E` is the electric field and
`Λ = m / (n q²)` is the London parameter. The electric field accelerates the carriers freely, with
no friction. This leads to zero resistance, which is shown in the module `ZeroResistance`.

The equation is an assumption of the London model, so we define it as a condition on the
electromagnetic potential and the current density.

## ii. Key results

- `LondonSuperconductor.FirstLondonEquation` : the first London equation `Λ ∂J/∂t = E`.

## iii. Table of contents

- A. The first London equation

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Time Space ElectromagneticPotential

namespace LondonSuperconductor

variable (S : LondonSuperconductor)

/-!

## A. The first London equation

-/

/-- The first London equation `Λ ∂J/∂t = E`: the electric field accelerates the supercurrent
without friction. Here `J` is the supercurrent density, `E` is the electric field and `Λ` is the
London parameter. -/
def FirstLondonEquation (c : SpeedOfLight) (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) : Prop :=
  ∀ t x, S.londonParameter • ∂ₜ (fun t => J.currentDensity c t x) t = V.electricField c t x

end LondonSuperconductor

end Electromagnetism
