/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ChargeDefect
/-!

# Charge selection in two-particle scattering

## i. Overview

Consider a channel in which a generator acts diagonally with the same real eigenvalue
function on every leg. Its eigenvalue on a pair is the sum of the individual charges.
An amplitude respecting the symmetry can be nonzero only between equal total charges.
We study this selection rule for ordinary complex amplitudes, not distributions.

## ii. Key results

- `TwoToTwoKinematics.RespectsCharge` : the diagonal selection rule.

## iii. Table of contents

- A. The diagonal selection rule

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

namespace TwoToTwoKinematics

/-!

## A. The diagonal selection rule

-/

variable {V : Type*} [AddCommGroup V] (K : TwoToTwoKinematics V)

/-- The selection rule for an amplitude `A` between eigenstates of an additive charge `q`.
In a basis that diagonalizes the charge, this says that the corresponding matrix element
of the commutator of the total charge and the scattering operator vanishes. -/
def RespectsCharge (A : ℂ) (q : V → ℝ) : Prop :=
  (K.chargeDefect q : ℂ) * A = 0

/-- A transition with nonzero amplitude respects a charge exactly when it is conserved. -/
lemma respectsCharge_iff_of_ne_zero {A : ℂ} (hA : A ≠ 0) (q : V → ℝ) :
    K.RespectsCharge A q ↔ K.chargeDefect q = 0 := by
  simp [RespectsCharge, hA]

/-- A mismatch of conserved charges forbids the transition. -/
lemma RespectsCharge.amplitude_eq_zero {K : TwoToTwoKinematics V} {A : ℂ} {q : V → ℝ}
    (h : K.RespectsCharge A q) (hne : K.chargeDefect q ≠ 0) : A = 0 :=
  (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hne)

end TwoToTwoKinematics
