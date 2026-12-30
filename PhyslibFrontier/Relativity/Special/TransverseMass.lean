/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SpeedOfLight
public import Mathlib.Analysis.Real.Sqrt
/-!

# Transverse mass

## i. Overview

For motion along a chosen longitudinal axis, transverse momentum contributes to
the energy even when longitudinal momentum vanishes.

## ii. Key results

- `Lorentz.transverseMass_neg` gives invariance under transverse momentum reversal.

## iii. Table of contents

- A. Transverse mass

## iv. References

* M. Tanabashi et al. (Particle Data Group), Review of Particle Physics (2018), “Kinematics”,
  [p. 1](https://pdg.lbl.gov/2018/reviews/rpp2018-rev-kinematics.pdf#page=1)
  (four-momentum and invariant mass). [ref: ParticleDataGroup:2018ovx]

At zero longitudinal momentum the invariant mass relation gives the transverse mass
as the energy divided by the speed of light squared. The definition here uses mass
units for the transverse momentum as well.

-/

@[expose] public section

namespace Lorentz

noncomputable section

open scoped Real

/-!

## A. Transverse mass

-/

/-- Transverse mass for rest mass `m`, where `q` is the transverse momentum divided
by the speed of light.
This is the invariant mass formula [ref: ParticleDataGroup:2018ovx] rearranged to
include the transverse momentum in the effective mass for longitudinal motion. -/
def transverseMass (m q : ℝ) : ℝ := √(m ^ 2 + q ^ 2)

variable (m q : ℝ)

@[simp]
lemma transverseMass_neg : transverseMass m (-q) = transverseMass m q := by
  simp [transverseMass]

lemma transverseMass_sq : transverseMass m q ^ 2 = m ^ 2 + q ^ 2 :=
  Real.sq_sqrt (by positivity)

lemma transverseMass_pos {m : ℝ} (hm : 0 < m) : 0 < transverseMass m q := by
  exact Real.sqrt_pos.2 (by positivity)

lemma two_mul_transverseMass_mul_transverseMass_pos (c : SpeedOfLight) {m n : ℝ}
    (q : ℝ) (hm : 0 < m) (hn : 0 < n) :
    0 < 2 * (transverseMass m q * c.val) * (transverseMass n q * c.val) := by
  have := c.pos
  have := transverseMass_pos q hm
  have := transverseMass_pos q hn
  positivity

end

end Lorentz
