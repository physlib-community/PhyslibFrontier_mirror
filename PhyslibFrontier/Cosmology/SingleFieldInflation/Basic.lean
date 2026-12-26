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

* D. Baumann, TASI Lectures on Inflation, section 6.2 (single-field slow-roll inflation, with the
  reduced Planck mass `M_pl`). https://ar5iv.labs.arxiv.org/html/0907.5424#S6.SS2.
  [ref: baumann_2009_tasi]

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
