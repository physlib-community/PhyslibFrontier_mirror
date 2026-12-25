/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.Basic
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.Basic
/-!

# The London penetration depth

## i. Overview

A magnetic field outside a superconductor reaches only a short distance into it. In the London
model this distance is the penetration depth `λ = √(Λ / μ₀)`. Here `Λ = m / (n q²)` is the London
parameter and `μ₀` is the permeability of free space.

The penetration depth sets the length scale in the screening equation `Δᵥ B = (1 / λ²) B` for the
magnetic field `B`. That equation is proved in the module `MeissnerEffect`.

## ii. Key results

- `LondonSuperconductor.penetrationDepth` : the London penetration depth `λ = √(Λ / μ₀)`.
- `LondonSuperconductor.penetrationDepth_sq` : the square of the penetration depth is `Λ / μ₀`.
- `LondonSuperconductor.penetrationDepth_pos` : the penetration depth is positive.

## iii. Table of contents

- A. The penetration depth

## iv. References

* F. London and H. London, The Electromagnetic Equations of the Supraconductor,
  Proc. R. Soc. Lond. A 149 (1935), 71–88, section 1, p. 72. Equation (3) is the screening
  equation for the time derivative `∂B/∂t`. Equation (4) is its integral over time. It holds
  for the field minus the field at the initial time. Equation (5) is the screening equation
  `Δᵥ B = (1 / λ²) B` for the field itself, in the units of the paper. Its solutions decrease
  exponentially away from the surface.
  In the publisher's PDF, p. 72 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=2>.
  [ref: london_london_1935]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the penetration
  depth). [ref: jackson1999classical]
* Wikipedia contributors, London equations, section London penetration depth. The penetration
  depth `λ = √(Λ / μ₀)` is written there with `Λ = m / (n q²)`. The section also gives the
  screening equation for the magnetic field.
  <https://en.wikipedia.org/wiki/London_equations#London_penetration_depth>.
  [ref: wikipedia_london_equations]

-/

@[expose] public section

namespace Electromagnetism

namespace LondonSuperconductor

variable (S : LondonSuperconductor)

/-!

## A. The penetration depth

-/

/-- The London penetration depth `λ = √(Λ / μ₀)`, the distance over which a magnetic field decays
into the superconductor. Here `Λ` is the London parameter and `μ₀` is the permeability of free
space. It follows from the equations of F. and H. London (1935). -/
noncomputable def penetrationDepth (𝓕 : FreeSpace) : ℝ :=
  √(S.londonParameter / 𝓕.μ₀)

lemma penetrationDepth_sq (𝓕 : FreeSpace) :
    S.penetrationDepth 𝓕 ^ 2 = S.londonParameter / 𝓕.μ₀ := by
  have := S.londonParameter_pos
  have := 𝓕.μ₀_pos
  rw [penetrationDepth, Real.sq_sqrt (by positivity)]

lemma penetrationDepth_pos (𝓕 : FreeSpace) : 0 < S.penetrationDepth 𝓕 := by
  have := S.londonParameter_pos
  have := 𝓕.μ₀_pos
  rw [penetrationDepth]
  positivity

end LondonSuperconductor

end Electromagnetism
