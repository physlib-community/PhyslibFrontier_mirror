/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.Basic
/-!

# The second London equation

## i. Overview

The London brothers described the electromagnetic behaviour of a superconductor with two equations
for the supercurrent density `J`. The second is `Λ ∇ × J = - B`, where `B` is the magnetic field
and `Λ = m / (n q²)` is the London parameter. A magnetic field in the superconductor comes with a
circulating supercurrent. This leads to the Meissner effect, which is shown in the module
`MeissnerEffect`.

The equation is an assumption of the London model, so we define it as a condition on the
electromagnetic potential and the current density.

## ii. Key results

- `LondonSuperconductor.SecondLondonEquation` : the second London equation `Λ ∇ × J = - B`.

## iii. Table of contents

- A. The second London equation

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

## A. The second London equation

-/

/-- The second London equation `Λ ∇ × J = - B`, relating the curl of the supercurrent to the
magnetic field. Here `J` is the supercurrent density, `B` is the magnetic field and `Λ` is the
London parameter. -/
def SecondLondonEquation (c : SpeedOfLight) (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) : Prop :=
  ∀ t, S.londonParameter • ∇ ⨯ (J.currentDensity c t) = - V.magneticField c t

end LondonSuperconductor

end Electromagnetism
