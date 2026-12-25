/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
/-!

# London superconductors

## i. Overview

In the London model, the current in a superconductor is carried by superconducting charge carriers
of number density `n`, charge `q` and mass `m`. These three numbers describe the superconductor.

For superconducting electrons `q = -e` and `m = mₑ`. For Cooper pairs `q = -2e` and `m = 2mₑ`,
and `n` is the density of pairs.

In this module we define the superconductor and its London parameter `Λ = m / (n q²)`, the
constant in the London equations. It has the same value for electrons and for Cooper pairs.

The model is phenomenological. The density `n` is an input, and is not derived from a microscopic
theory such as BCS theory.

The rest of the London theory is in the other modules of this folder:

* `PenetrationDepth` : the distance over which a magnetic field decays into the superconductor.
* `FirstLondonEquation` : the electric field accelerates the supercurrent without friction, so a
  steady supercurrent flows with no electric field.
* `SecondLondonEquation` : the curl of the supercurrent is fixed by the magnetic field.
* `MeissnerEffect` : the superconductor expels a magnetic field from its bulk.
* `IsHalfSpaceSolution` : a magnetic field decays below the flat surface of a superconductor.

## ii. Key results

- `LondonSuperconductor` : the density, charge and mass of the superconducting carriers.
- `LondonSuperconductor.londonParameter` : the London parameter `Λ = m / (n q²)`.

## iii. Table of contents

- A. The London superconductor
- B. The London parameter

## iv. References

* F. London and H. London, The Electromagnetic Equations of the Supraconductor,
  Proc. R. Soc. Lond. A 149 (1935), 71–88, the original paper of the London model. The London
  parameter `Λ` is defined with equation (1) in the introduction, p. 71. The two London
  equations are equation (1) in the introduction, p. 71, and equation (6) in section 1, p. 73.
  In the publisher's PDF, p. 71 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=1> and p. 73 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=3>.
  [ref: london_london_1935]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations). [ref: jackson1999classical]
* Wikipedia contributors, London equations, section Description. The two London equations are
  written there with the constant `n q² / m`, the inverse of the London parameter.
  <https://en.wikipedia.org/wiki/London_equations#Description>.
  [ref: wikipedia_london_equations]

-/

@[expose] public section

namespace Electromagnetism

/-!

## A. The London superconductor

-/

/-- A superconductor in the London model, given by the number density, charge and mass of
its superconducting charge carriers. The model is due to F. and H. London (1935). -/
structure LondonSuperconductor where
  /-- The number density of the superconducting charge carriers. -/
  carrierDensity : ℝ
  /-- The charge of one superconducting charge carrier. -/
  carrierCharge : ℝ
  /-- The mass of one superconducting charge carrier. -/
  carrierMass : ℝ
  carrierDensity_pos : 0 < carrierDensity
  carrierCharge_ne_zero : carrierCharge ≠ 0
  carrierMass_pos : 0 < carrierMass

namespace LondonSuperconductor

variable (S : LondonSuperconductor)

/-!

## B. The London parameter

-/

/-- The London parameter `Λ = m / (n q²)`, where `n`, `q` and `m` are the number density, charge
and mass of the superconducting carriers. It measures the inertia of the carriers. The smaller it
is, the more strongly the superconductor screens magnetic fields. -/
noncomputable def londonParameter : ℝ :=
  S.carrierMass / (S.carrierDensity * S.carrierCharge ^ 2)

lemma londonParameter_pos : 0 < S.londonParameter := by
  have := S.carrierDensity_pos
  have := S.carrierMass_pos
  have := S.carrierCharge_ne_zero
  rw [londonParameter]
  positivity

lemma londonParameter_ne_zero : S.londonParameter ≠ 0 := S.londonParameter_pos.ne'

end LondonSuperconductor

end Electromagnetism
