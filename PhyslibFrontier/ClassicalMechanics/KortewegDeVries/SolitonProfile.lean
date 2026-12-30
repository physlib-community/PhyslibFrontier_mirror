/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
/-!

# The one-soliton profile of the Korteweg–de Vries equation

## i. Overview

A solitary depression of inverse width `k > 0` travels to the right without changing shape.
Its depth is `2 * k ^ 2` and its speed is `4 * k ^ 2`. We take `x₀` to be the initial
centre, the negative of the shift in Torrielli's equation (5.2).

We express the squared hyperbolic secant in terms of the hyperbolic tangent.
The profile solves the integrated travelling wave equation with zero constant term.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.solitonProfile_eq_div_cosh_sq` gives the profile
  in terms of the hyperbolic secant.
- `ClassicalMechanics.KortewegDeVries.deriv_deriv_solitonProfile` gives its curvature.

## iii. Table of contents

- A. The solitary wave profile

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [equation (5.2)](https://arxiv.org/pdf/1606.02946#page=24) and
  [equation (5.29)](https://arxiv.org/pdf/1606.02946#page=29).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. The solitary wave profile

-/

/-- The initial KdV soliton profile with centre `x₀` and inverse width `k`.
Changing the sign of `k` leaves the profile unchanged and zero gives the zero field. -/
def solitonProfile (k x₀ x : ℝ) : ℝ :=
  2 * k ^ 2 * (Real.tanh (k * (x - x₀)) ^ 2 - 1)

variable (k x₀ : ℝ)

lemma solitonProfile_eq_tanh_sq_sub_one (x : ℝ) : solitonProfile k x₀ x =
    2 * k ^ 2 * (Real.tanh (k * (x - x₀)) ^ 2 - 1) := rfl

/-- The KdV soliton profile is a negative multiple of the squared hyperbolic secant
for nonzero inverse width. -/
lemma solitonProfile_eq_div_cosh_sq (x : ℝ) : solitonProfile k x₀ x =
    -(2 * k ^ 2) / Real.cosh (k * (x - x₀)) ^ 2 := by
  rw [solitonProfile_eq_tanh_sq_sub_one, Real.tanh_eq_sinh_div_cosh]
  have h := (Real.cosh_pos (k * (x - x₀))).ne'
  field_simp
  rw [Real.sinh_sq]
  ring

lemma hasDerivAt_solitonProfile (x : ℝ) : HasDerivAt (solitonProfile k x₀)
    (-2 * k * Real.tanh (k * (x - x₀)) * solitonProfile k x₀ x) x := by
  have h := ((hasDerivAt_id' x).sub_const x₀).const_mul k
  convert ((((hasDerivAt_tanh _).comp x h).pow 2).sub_const 1).const_mul (2 * k ^ 2) using 1
  · rfl
  simp only [Function.comp_apply, solitonProfile_eq_tanh_sq_sub_one]
  ring

lemma deriv_solitonProfile (x : ℝ) : deriv (solitonProfile k x₀) x =
    -2 * k * Real.tanh (k * (x - x₀)) * solitonProfile k x₀ x :=
  (hasDerivAt_solitonProfile k x₀ x).deriv

lemma hasDerivAt_deriv_solitonProfile (x : ℝ) : HasDerivAt (deriv (solitonProfile k x₀))
    (4 * k ^ 2 * solitonProfile k x₀ x + 3 * solitonProfile k x₀ x ^ 2) x := by
  have h := ((hasDerivAt_id' x).sub_const x₀).const_mul k
  have ht := ((hasDerivAt_tanh _).comp x h).const_mul (-2 * k)
  rw [funext (deriv_solitonProfile k x₀)]
  convert ht.mul (hasDerivAt_solitonProfile k x₀ x) using 1
  · rfl
  simp only [Function.comp_apply, solitonProfile_eq_tanh_sq_sub_one]
  ring

/-- The KdV soliton profile satisfies the integrated travelling wave equation
with zero integration constant. -/
lemma deriv_deriv_solitonProfile (x : ℝ) : deriv (deriv (solitonProfile k x₀)) x =
    4 * k ^ 2 * solitonProfile k x₀ x + 3 * solitonProfile k x₀ x ^ 2 :=
  (hasDerivAt_deriv_solitonProfile k x₀ x).deriv

end ClassicalMechanics.KortewegDeVries
