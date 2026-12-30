/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.RindlerFrame.Basic
/-!

# Stationary Rindler observers

## i. Overview

An observer at fixed Rindler position follows a hyperbola in Minkowski spacetime.
We parametrize this worldline by proper time and compute the observer's four-velocity,
four-acceleration and proper acceleration in units where the speed of light is one.

## ii. Key results

- `RindlerFrame.intervalSquared_deriv_worldline` : the four-velocity is unit timelike.
- `RindlerFrame.properAcceleration_eq` : the acceleration measured by each observer.

## iii. Table of contents

- A. Stationary observers

## iv. References

* L. C. B. Crispino, A. Higuchi and G. E. A. Matsas, The Unruh effect and its applications,
  [section II.B](https://arxiv.org/pdf/0710.5373#page=6). [ref: crispino2008_unruh]

-/

@[expose] public noncomputable section

open Real

namespace RindlerFrame

variable (R : RindlerFrame)
local notation "a" => R.accelerationScale

/-!
## A. Stationary observers
-/

/-- The worldline of an observer at fixed Rindler position `ξ`, expressed in inertial coordinates
and parametrized by proper time
`τ` measured from the instant of rest. -/
def worldline (ξ τ : ℝ) : ℝ × ℝ := R.toMinkowski (exp (-(a * ξ)) * τ, ξ)

/-- At the Rindler origin, coordinate time is proper time. -/
lemma worldline_zero (τ : ℝ) : R.worldline 0 τ = R.toMinkowski (τ, 0) := by
  simp [worldline]

/-- The rapidity of a stationary Rindler observer relative to the inertial frame. -/
def rapidity (ξ τ : ℝ) : ℝ := a * (exp (-(a * ξ)) * τ)

lemma hasDerivAt_rapidity (ξ τ : ℝ) :
    HasDerivAt (R.rapidity ξ) (a * exp (-(a * ξ))) τ := by
  simpa [rapidity] using! (((hasDerivAt_id' τ).const_mul (exp (-(a * ξ)))).const_mul a)

/-- The four-velocity of a stationary Rindler observer is a boost of the inertial time axis. -/
lemma hasDerivAt_worldline (ξ τ : ℝ) :
    HasDerivAt (R.worldline ξ) (cosh (R.rapidity ξ τ), sinh (R.rapidity ξ τ)) τ := by
  have h := R.hasDerivAt_toMinkowski ((hasDerivAt_id' τ).const_mul (exp (-(a * ξ))))
    (hasDerivAt_const τ ξ)
  convert h using 1
  · rfl
  ext <;> simp [tangent, rapidity, exp_neg] <;> field_simp

lemma deriv_worldline (ξ τ : ℝ) :
    deriv (R.worldline ξ) τ = (cosh (R.rapidity ξ τ), sinh (R.rapidity ξ τ)) :=
  (R.hasDerivAt_worldline ξ τ).deriv

/-- A stationary Rindler observer moves towards increasing inertial time. -/
lemma fst_deriv_worldline_pos (ξ τ : ℝ) : 0 < (deriv (R.worldline ξ) τ).1 := by
  rw [R.deriv_worldline]
  exact cosh_pos _

/-- The proper-time tangent to a stationary Rindler observer's worldline is unit timelike. -/
lemma intervalSquared_deriv_worldline (ξ τ : ℝ) :
    intervalSquared (deriv (R.worldline ξ) τ) = -1 := by
  rw [R.deriv_worldline]
  simp only [intervalSquared]
  linarith [cosh_sq_sub_sinh_sq (R.rapidity ξ τ)]

/-- The four-acceleration of a stationary Rindler observer points along the boosted
spatial axis. -/
lemma hasDerivAt_deriv_worldline (ξ τ : ℝ) :
    HasDerivAt (deriv (R.worldline ξ))
      (sinh (R.rapidity ξ τ) * (a * exp (-(a * ξ))),
       cosh (R.rapidity ξ τ) * (a * exp (-(a * ξ)))) τ := by
  rw [show deriv (R.worldline ξ) = _ from funext (R.deriv_worldline ξ)]
  exact (R.hasDerivAt_rapidity ξ τ).cosh.prodMk (R.hasDerivAt_rapidity ξ τ).sinh

/-- The squared length of a stationary Rindler observer's four-acceleration is independent
of proper time. -/
lemma intervalSquared_deriv_deriv_worldline (ξ τ : ℝ) :
    intervalSquared (deriv (deriv (R.worldline ξ)) τ) = (a * exp (-(a * ξ))) ^ 2 := by
  rw [(R.hasDerivAt_deriv_worldline ξ τ).deriv]
  simp only [intervalSquared]
  linear_combination (a * exp (-(a * ξ))) ^ 2 * cosh_sq_sub_sinh_sq (R.rapidity ξ τ)

/-- Proper acceleration of the observer at Rindler position `ξ` at proper time `τ`,
measured by the invariant length of the four-acceleration. -/
def properAcceleration (ξ τ : ℝ) : ℝ :=
  √(intervalSquared (deriv (deriv (R.worldline ξ)) τ))

/-- Each stationary Rindler observer has constant proper acceleration that decreases
exponentially with Rindler position. -/
lemma properAcceleration_eq (ξ τ : ℝ) :
    R.properAcceleration ξ τ = a * exp (-(a * ξ)) := by
  simp only [properAcceleration, R.intervalSquared_deriv_deriv_worldline,
    sqrt_sq (mul_pos R.accelerationScale_pos (exp_pos _)).le]

/-- The observer at the Rindler origin measures the frame's acceleration scale. -/
@[simp]
lemma properAcceleration_zero (τ : ℝ) : R.properAcceleration 0 τ = a := by
  simp [R.properAcceleration_eq]

end RindlerFrame
