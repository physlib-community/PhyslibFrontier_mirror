/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
/-!

# The integral of a product of two Gaussians

## i. Overview

In physics, the integral of a product of two Gaussians with different centres is the integral over
the boundary position of the bulk point in the three-point Witten diagram in anti-de Sitter space,
once its bulk-to-boundary propagators are written with Schwinger parameters. The two centres are
then the boundary points of two operators. This file gives that integral on a finite-dimensional
real inner product space.

The product of two Gaussians with different centres is again a Gaussian. Its width parameter is
the sum of the two width parameters, and it is damped by a Gaussian in the distance between the
two centres. Its integral over the whole space follows from the integral of a single Gaussian.

## ii. Key results

- `GaussianFourier.integral_rexp_neg_mul_sq_norm_sub_add_mul_sq_norm_sub` : the integral of the
  product of two Gaussians with different centres.

## iii. Table of contents

- A. The product of two Gaussians

## iv. References

* Wikipedia contributors, Gaussian function, sections "Properties", the product of two Gaussians,
  and "Multi-dimensional Gaussian function", the integral over the whole space.
  <https://en.wikipedia.org/wiki/Gaussian_function#Properties>.
  [ref: wikipedia_gaussian_function]

-/

@[expose] public section

open MeasureTheory Real

namespace GaussianFourier

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

/-!

## A. The product of two Gaussians

-/

/-- The integral of the product of two Gaussians with centres `a` and `b` and width parameters
`s` and `t` is the integral of a Gaussian with width parameter `s + t`, times a Gaussian in the
distance between the centres. -/
lemma integral_rexp_neg_mul_sq_norm_sub_add_mul_sq_norm_sub {s t : ℝ} (hst : 0 < s + t)
    (a b : V) :
    ∫ v : V, rexp (-(s * ‖v - a‖ ^ 2 + t * ‖v - b‖ ^ 2)) =
      (π / (s + t)) ^ (Module.finrank ℝ V / 2 : ℝ) * rexp (-(s * t / (s + t) * ‖a - b‖ ^ 2)) := by
  have h (v : V) : rexp (-(s * ‖v - a‖ ^ 2 + t * ‖v - b‖ ^ 2)) =
      rexp (-(s + t) * ‖v - (s + t)⁻¹ • (s • a + t • b)‖ ^ 2) *
        rexp (-(s * t / (s + t) * ‖a - b‖ ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    simp only [norm_sub_sq_real, norm_smul, inner_smul_right, inner_add_right, norm_add_sq_real,
      inner_smul_left, Real.norm_eq_abs, mul_pow, sq_abs, RCLike.conj_to_real]
    have := hst.ne'
    field_simp
    ring
  simp_rw [h]
  rw [integral_mul_const, integral_sub_right_eq_self (fun v => rexp (-(s + t) * ‖v‖ ^ 2)),
    integral_rexp_neg_mul_sq_norm hst]

end GaussianFourier
