/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.Basic
/-!

# Momentum scale for cyclotron motion

## i. Overview

The same momentum scale makes both cyclotron ladder operators dimensionless.
It depends on the magnetic field and the charge but not on the gauge.

## ii. Key results

- `LandauSystem.momentumScale_pos` gives positivity for positive charge times field.

## iii. Table of contents

- A. Cyclotron momentum scale

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, ladder operators following (1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Constants

variable (S : LandauSystem)

/-!

## A. Cyclotron momentum scale

-/

/-- Momentum scale for the cyclotron ladder operators at positive charge times magnetic field. -/
def momentumScale : ℝ := Real.sqrt (2 * ℏ.val * (S.charge * S.field))

lemma momentumScale_pos (h : 0 < S.charge * S.field) : 0 < S.momentumScale :=
  Real.sqrt_pos.mpr (mul_pos (mul_pos (by norm_num) ℏ_pos) h)

lemma momentumScale_sq (h : 0 < S.charge * S.field) :
    S.momentumScale ^ 2 = 2 * ℏ.val * (S.charge * S.field) :=
  Real.sq_sqrt (mul_pos (mul_pos (by norm_num) ℏ_pos) h).le

end QuantumMechanics.LandauSystem
