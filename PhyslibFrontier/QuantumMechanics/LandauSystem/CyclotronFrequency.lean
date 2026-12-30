/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.MomentumScale
/-!

# Cyclotron frequency

## i. Overview

We use the signed angular frequency of cyclotron motion, positive when the product
of charge and magnetic field is positive.

## ii. Key results

- `LandauSystem.cyclotronFrequency_pos` gives the sign in the ladder convention.

## iii. Table of contents

- A. Signed cyclotron frequency

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, equation (1.3),
  https://arxiv.org/pdf/1606.06687#page=9. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

variable (S : LandauSystem)

/-!

## A. Signed cyclotron frequency

-/

/-- The signed cyclotron angular frequency of the particle in the uniform field. -/
def cyclotronFrequency : ℝ := S.charge * S.field / S.mass

lemma cyclotronFrequency_pos (h : 0 < S.charge * S.field) : 0 < S.cyclotronFrequency :=
  div_pos h S.mass_pos

open Constants

lemma ℏ_mul_cyclotronFrequency_ne_zero (h : 0 < S.charge * S.field) :
    (ℏ.val : ℂ) * S.cyclotronFrequency ≠ 0 := by
  exact_mod_cast (mul_pos ℏ_pos (S.cyclotronFrequency_pos h)).ne'


end QuantumMechanics.LandauSystem
