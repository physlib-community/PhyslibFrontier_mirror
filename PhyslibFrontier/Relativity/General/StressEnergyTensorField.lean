/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
/-!

# Stress-energy fields on Minkowski spacetime

## i. Overview

The source of the gravitational field is given in inertial coordinates with both indices
lowered. This description does not require a choice of gravitational gauge.

## ii. Key results

- `StressEnergyTensorField` : stress-energy fields on minkowski spacetime.

## iii. Table of contents

- A. Stress-energy fields on Minkowski spacetime

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2,
  source components (2.48)–(2.50) on page 11
  <https://arxiv.org/pdf/gr-qc/0501041#page=11> and
  field equation following (2.61) on page 11 <https://arxiv.org/pdf/gr-qc/0501041#page=11>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. Stress-energy fields on Minkowski spacetime

-/

/-- A stress-energy source specified by its covariant components on Minkowski spacetime.
`StressEnergyTensorField` imposes neither symmetry nor conservation. -/
structure StressEnergyTensorField (d : ℕ) where
  /-- Components with both spacetime indices lowered. -/
  val : SpaceTime d → (Fin 1 ⊕ Fin d) → (Fin 1 ⊕ Fin d) → ℝ

end GeneralRelativity
