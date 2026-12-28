/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.Energy
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.SchwarzschildThermodynamicConstants.Entropy
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.SchwarzschildThermodynamicConstants.HawkingTemperature
/-!

# First law for Schwarzschild black holes

## i. Overview

Along the Schwarzschild family, the entropy derivative grows linearly with mass.
The Hawking temperature falls inversely with mass, so their product equals the
constant energy gained per unit mass.

## ii. Key results

- `SchwarzschildThermodynamicConstants.first_law` : the first law for positive mass.

## iii. Table of contents

- A. First law

## iv. References

* Robert M. Wald, The Thermodynamics of Black Holes, equations (7) and (10),
  https://arxiv.org/pdf/gr-qc/9912119#page=8 and
  https://arxiv.org/pdf/gr-qc/9912119#page=11. [ref: wald2001_black_holes]

-/

@[expose] public section

open Real

namespace SchwarzschildThermodynamicConstants

variable (B : SchwarzschildThermodynamicConstants)

/-!

## A. First law

-/

/-- When the mass of a positive-mass Schwarzschild black hole varies, the first-order change
in rest energy equals the Hawking temperature times the first-order change in entropy. -/
lemma first_law {M : ℝ} (hM : 0 < M) :
    deriv B.energy M = B.hawkingTemperature M * deriv B.entropy M := by
  rw [(B.toSchwarzschildConstants.hasDerivAt_energy M).deriv,
    (B.hasDerivAt_entropy M).deriv, hawkingTemperature_def]
  field_simp [B.gravitationalConstant_pos.ne', B.speedOfLight.val_pos.ne',
    B.reducedPlanckConstant_pos.ne', B.boltzmannConstant.val_pos.ne', pi_pos.ne']

end SchwarzschildThermodynamicConstants
