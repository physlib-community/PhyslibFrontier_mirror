/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# Single-field inflation

## i. Overview

In single-field inflation the early accelerated expansion of the universe is driven by the potential
energy `V(φ)` of one scalar field, the inflaton `φ`. A model of this kind is given by the potential
`V` and the reduced Planck mass `M`, which sets the strength of gravity.

The units are natural, with `ħ = c = 1`. The field and the reduced Planck mass are both energies.

## ii. Key results

- `Cosmology.SingleFieldInflation` : the inflaton potential `V` and the reduced Planck mass `M`.

## iii. Table of contents

- A. The inflaton potential and the reduced Planck mass

## iv. References

* D. Baumann, TASI Lectures on Inflation, Section 6.1, equation (61) (a scalar field with
  the potential `V(φ)` as the source of inflation).
  <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E61>. [ref: baumann_2009_tasi]
* D. Baumann, TASI Lectures on Inflation, Section 2, under "Notation" (the reduced Planck mass).
  <https://ar5iv.labs.arxiv.org/html/0907.5424#S2>. [ref: baumann_2009_tasi]
* D. Baumann, TASI Lectures on Inflation, Section 6.2 (single-field slow-roll inflation, with the
  reduced Planck mass `M_pl`). <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.SS2>.
  [ref: baumann_2009_tasi]
* A. Linde, Inflationary Cosmology, Lect. Notes Phys. 738 (2008), 1–54, Section 1 (a history of
  inflation, which cites the four papers below).
  <https://ar5iv.labs.arxiv.org/html/0705.0164#S1>. [ref: linde_2008]
* A. H. Guth, The Inflationary Universe: A Possible Solution to the Horizon and Flatness Problems,
  Phys. Rev. D 23 (1981), 347–356 (the proposal of inflation as the solution of these problems).
  <https://doi.org/10.1103/PhysRevD.23.347>. [ref: guth_1981]
* A. D. Linde, A New Inflationary Universe Scenario: A Possible Solution of the Horizon, Flatness,
  Homogeneity, Isotropy and Primordial Monopole Problems, Phys. Lett. B 108 (1982), 389–393 (the
  proposal of new inflation). <https://doi.org/10.1016/0370-2693(82)91219-9>. [ref: linde_1982]
* A. Albrecht and P. J. Steinhardt, Cosmology for Grand Unified Theories with Radiatively Induced
  Symmetry Breaking, Phys. Rev. Lett. 48 (1982), 1220–1223 (also on new inflation).
  <https://doi.org/10.1103/PhysRevLett.48.1220>. [ref: albrecht_steinhardt_1982]
* A. D. Linde, Chaotic inflation, Phys. Lett. B 129 (1983), 177–181 (the proposal of chaotic
  inflation). <https://doi.org/10.1016/0370-2693(83)90837-7>. [ref: linde_1983]

-/

@[expose] public section

/-!

## A. The inflaton potential and the reduced Planck mass

-/

/-- A model of inflation driven by a single scalar field, the inflaton. -/
structure Cosmology.SingleFieldInflation where
  /-- The potential energy density `V(φ)` of the inflaton, a function of the field value `φ`. -/
  potential : ℝ → ℝ
  /-- The reduced Planck mass `M = 1/√(8πG)`, with `G` Newton's gravitational constant. -/
  reducedPlanckMass : ℝ
  reducedPlanckMass_pos : 0 < reducedPlanckMass

namespace Cosmology.SingleFieldInflation

variable (I : SingleFieldInflation)

/-- The reduced Planck mass is nonzero. -/
lemma reducedPlanckMass_ne_zero : I.reducedPlanckMass ≠ 0 := I.reducedPlanckMass_pos.ne'

end Cosmology.SingleFieldInflation
