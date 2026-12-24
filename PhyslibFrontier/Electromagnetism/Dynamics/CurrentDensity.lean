/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
/-!

# Time dependence of the curl of the current density

## i. Overview

The curl `∇ × J` of the current density appears in the London theory of superconductors and in the
wave equation for the magnetic field. To take its time derivative at a fixed point, it must be
differentiable in time. Here we show that it is, for a twice differentiable Lorentz current
density.

## ii. Key results

- `Electromagnetism.LorentzCurrentDensity.curl_currentDensity_differentiable_time` : at a fixed
  point, the curl of the current density is differentiable in time.

## iii. Table of contents

- A. Differentiability of the curl of the current density

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations of a superconductor). [ref: jackson1999classical]
* Wikipedia contributors, London equations, section Description, the second London equation.
  It sets the curl of the supercurrent density proportional to the magnetic field.
  <https://en.wikipedia.org/wiki/London_equations#Description>.
  [ref: wikipedia_london_equations]
* Wikipedia contributors, Inhomogeneous electromagnetic wave equation, section SI units,
  subsection E and B fields, the wave equation for the magnetic field. Its source is
  proportional to `∇ × J`.
  <https://en.wikipedia.org/wiki/Inhomogeneous_electromagnetic_wave_equation#E_and_B_fields>.
  [ref: wikipedia_inhomogeneous_electromagnetic_wave_equation]

-/

@[expose] public section

namespace Electromagnetism

open Space

namespace LorentzCurrentDensity

/-!

## A. Differentiability of the curl of the current density

-/

/-- At a fixed point of space, the curl `∇ × J` of the current density of a twice differentiable
Lorentz current density is differentiable in time. -/
lemma curl_currentDensity_differentiable_time {c : SpeedOfLight} {J : LorentzCurrentDensity 3}
    (hJ : ContDiff ℝ 2 J) (x : Space) :
    Differentiable ℝ (fun t => (∇ ⨯ J.currentDensity c t) x) :=
  curl_differentiable_time _ (currentDensity_ContDiff hJ) x

end LorentzCurrentDensity

end Electromagnetism
