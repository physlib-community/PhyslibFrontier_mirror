/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.Basic
/-!

# Mass of a Schwarzschild–anti-de Sitter black hole

## i. Overview

The horizon is where the metric function vanishes. This condition fixes the mass in terms of the
horizon radius, and the mass grows with that radius.

## ii. Key results

- `SchwarzschildAdSConstants.horizonMass` : the mass as a function of the horizon radius.
- `SchwarzschildAdSConstants.metricFunction_eq_zero_iff` : the horizon condition.
- `SchwarzschildAdSConstants.strictMono_horizonMass` : the mass grows with the horizon radius.

## iii. Table of contents

- A. Horizon mass

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (15) and the metric function below it,
  https://arxiv.org/html/2009.00291v4#S3.E15. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

/-!

## A. Horizon mass

-/

/-- The mass of the Schwarzschild–anti-de Sitter black hole with horizon radius `rh`. -/
noncomputable def horizonMass (rh : ℝ) : ℝ :=
  rh * (1 + rh ^ 2 / B.adsRadius ^ 2) / (2 * B.gravitationalConstant)

lemma horizonMass_def (rh : ℝ) : B.horizonMass rh =
    rh * (1 + rh ^ 2 / B.adsRadius ^ 2) / (2 * B.gravitationalConstant) := rfl

/-- The metric function of a Schwarzschild–anti-de Sitter black hole vanishes at a radius exactly
when its mass is that of the black hole with its horizon at that radius. -/
lemma metricFunction_eq_zero_iff (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    B.metricFunction M r = 0 ↔ M = B.horizonMass r := by
  have hG := B.gravitationalConstant_pos.ne'
  have h : B.metricFunction M r =
      2 * B.gravitationalConstant / r * (B.horizonMass r - M) := by
    rw [metricFunction_def, horizonMass_def]
    field_simp
    ring
  rw [h, mul_eq_zero, or_iff_right (div_ne_zero (mul_ne_zero two_ne_zero hG) hr),
    sub_eq_zero, eq_comm]

lemma hasDerivAt_horizonMass (rh : ℝ) :
    HasDerivAt B.horizonMass
      ((1 + 3 * rh ^ 2 / B.adsRadius ^ 2) / (2 * B.gravitationalConstant)) rh := by
  refine (((hasDerivAt_id' rh).mul
    (((hasDerivAt_pow 2 rh).div_const (B.adsRadius ^ 2)).const_add 1)).div_const
    (2 * B.gravitationalConstant)).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, one_mul]
  ring

/-- A Schwarzschild–anti-de Sitter black hole gains mass as its horizon radius grows. -/
lemma deriv_horizonMass_pos (rh : ℝ) : 0 < deriv B.horizonMass rh := by
  rw [(B.hasDerivAt_horizonMass rh).deriv]
  have := B.gravitationalConstant_pos
  positivity

/-- A Schwarzschild–anti-de Sitter black hole with a larger horizon radius has a larger mass. -/
lemma strictMono_horizonMass : StrictMono B.horizonMass :=
  strictMono_of_deriv_pos B.deriv_horizonMass_pos

end SchwarzschildAdSConstants
