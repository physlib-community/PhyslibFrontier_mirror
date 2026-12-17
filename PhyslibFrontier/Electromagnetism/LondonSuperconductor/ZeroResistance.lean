/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.FirstLondonEquation
/-!

# Zero resistance of a London superconductor

## i. Overview

A superconductor carries a steady current with no electric field driving it. This is zero
resistance. In an ordinary conductor, Ohm's law requires an electric field to keep a current
flowing.

In the London model zero resistance follows from the first London equation `Λ ∂J/∂t = E`, where
`J` is the supercurrent density and `Λ` is the London parameter. An electric field makes the
supercurrent change in time, so a steady supercurrent means `E = 0`.

## ii. Key results

- `LondonSuperconductor.electricField_eq_zero_of_firstLondonEquation` : a steady supercurrent
  flows with no electric field.

## iii. Table of contents

- A. A steady supercurrent needs no electric field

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

## A. A steady supercurrent needs no electric field

-/

/-- Zero resistance: where the supercurrent is steady, the electric field vanishes. The current
flows with no voltage to drive it. -/
lemma electricField_eq_zero_of_firstLondonEquation {c : SpeedOfLight}
    {V : ElectromagneticPotential 3} {J : LorentzCurrentDensity 3}
    (h : S.FirstLondonEquation c V J) {t : Time} {x : Space}
    (hJ : ∂ₜ (fun t => J.currentDensity c t x) t = 0) :
    V.electricField c t x = 0 := by
  rw [← h t x, hJ, smul_zero]

end LondonSuperconductor

end Electromagnetism
