/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Topology
/-!

# Charge imbalance in two-particle scattering

## i. Overview

Consider a channel in which a generator acts diagonally with the same real eigenvalue
function on every leg. Its eigenvalue on a pair is the sum of the individual charges.
We compare incoming and outgoing totals for each scattering configuration.
For a squared momentum component, the difference factors into projected momentum transfers.

## ii. Key results

- `TwoToTwoKinematics.chargeDefect_squared` : imbalance for a squared momentum component.

## iii. Table of contents

- A. Imbalance of additive charges

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

namespace TwoToTwoKinematics

/-!

## A. Imbalance of additive charges

-/

variable {V : Type*} [AddCommGroup V] (K : TwoToTwoKinematics V)

/-- Incoming minus outgoing total charge for a one-particle charge function `q`.
The signs of the outgoing momenta are restored before evaluating the charge. -/
def chargeDefect (q : V → ℝ) : ℝ :=
  q (K.momentum 0) + q (K.momentum 1) - (q (-K.momentum 2) + q (-K.momentum 3))

/-- A one-particle charge is conserved exactly when the incoming total equals the outgoing total,
with the outgoing four-momenta restored to their physical signs. -/
lemma chargeDefect_eq_zero_iff (q : V → ℝ) : K.chargeDefect q = 0 ↔
    q (K.momentum 0) + q (K.momentum 1) = q (-K.momentum 2) + q (-K.momentum 3) :=
  sub_eq_zero

/-- A constant one-particle charge is conserved in every two-to-two transition. -/
lemma chargeDefect_const (a : ℝ) : K.chargeDefect (fun _ => a) = 0 :=
  sub_self _

/-- The charge imbalance is additive in the one-particle generator. -/
lemma chargeDefect_add (q r : V → ℝ) :
    K.chargeDefect (q + r) = K.chargeDefect q + K.chargeDefect r := by
  simp only [chargeDefect, Pi.add_apply]
  abel

/-- Rescaling a one-particle charge rescales the total imbalance. -/
lemma chargeDefect_smul (a : ℝ) (q : V → ℝ) :
    K.chargeDefect (a • q) = a * K.chargeDefect q := by
  simp only [chargeDefect, Pi.smul_apply, smul_eq_mul, mul_sub, mul_add]

/-- Any additive component of momentum is conserved. -/
lemma chargeDefect_addMonoidHom (f : V →+ ℝ) : K.chargeDefect f = 0 := by
  rw [chargeDefect, ← map_add, ← map_add, K.momentum_zero_add_momentum_one, neg_add, sub_self]

section

variable [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- A continuous one-particle charge gives a continuous imbalance. -/
lemma continuous_chargeDefect {q : V → ℝ} (hq : Continuous q) :
    Continuous fun P : TwoToTwoKinematics V => P.chargeDefect q := by
  exact ((hq.comp (continuous_momentum 0)).add (hq.comp (continuous_momentum 1))).sub
    ((hq.comp (continuous_momentum 2).neg).add (hq.comp (continuous_momentum 3).neg))

end

variable [Module ℝ V]

/-- The imbalance in a squared momentum component factors into the two projected
momentum transfers. -/
lemma chargeDefect_squared (f : V →ₗ[ℝ] ℝ) :
    K.chargeDefect (fun p => f p ^ 2) =
      -2 * (f (K.momentum 0 + K.momentum 2) * f (K.momentum 1 + K.momentum 2)) := by
  have h := congrArg f K.momentum_zero_add_momentum_one
  simp only [map_neg, map_add] at h
  have h₃ : f (K.momentum 3) = -(f (K.momentum 0) + f (K.momentum 1) + f (K.momentum 2)) := by
    linarith
  simp only [chargeDefect, map_neg, map_add, h₃]
  ring

end TwoToTwoKinematics
