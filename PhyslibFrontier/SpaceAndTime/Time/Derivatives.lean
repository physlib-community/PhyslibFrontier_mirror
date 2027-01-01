/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Time.Derivatives
/-!

# Derivatives of real functions of time

## i. Overview

The derivative of a real function of time `Time → ℝ` obeys the usual rules of calculus. Physlib's
`Time.deriv_add`, `Time.deriv_fun_sum` and `Time.deriv_mul_const` cover sums and products with a
constant on the right. Here we add a constant factor on the left and the square of a function.
They give the rate of change of quantities such as the energy density of a field, which is a
constant times a sum of squares of fields.

## ii. Key results

- `Time.deriv_const_mul` : a constant factor passes through the time derivative.
- `Time.deriv_sq` : the time derivative of the square of a function.

## iii. Table of contents

- A. Derivatives of constant multiples
- B. Derivatives of squares

## iv. References

* None.

-/

@[expose] public section

namespace Time

open Time

/-!

## A. Derivatives of constant multiples

-/

lemma deriv_const_mul (c : ℝ) {f : Time → ℝ} {t : Time} (hf : DifferentiableAt ℝ f t) :
    ∂ₜ (fun s => c * f s) t = c * ∂ₜ f t := by
  simp only [Time.deriv_eq]
  rw [fderiv_const_mul hf]
  simp

/-!

## B. Derivatives of squares

-/

lemma deriv_sq {f : Time → ℝ} {t : Time} (hf : DifferentiableAt ℝ f t) :
    ∂ₜ (fun s => f s ^ 2) t = 2 * f t * ∂ₜ f t := by
  simp only [Time.deriv_eq]
  rw [fderiv_fun_pow 2 hf]
  simp

end Time
