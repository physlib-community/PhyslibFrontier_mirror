/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.Real.Pi.Bounds
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.HorizonMass
/-!

# Hawking temperature of a Schwarzschild–anti-de Sitter black hole

## i. Overview

The Hawking temperature is the surface gravity `f'(rh)/2` of the horizon divided by `2π`. It
falls with the horizon radius `rh` for small black holes and rises for large ones. Its minimum is
at `rh = L/√3`, where `L` is the anti-de Sitter radius. At `rh = L` the temperature is
`1/(πL)`.

## ii. Key results

- `SchwarzschildAdSConstants.hawkingTemperature_eq` : the temperature as a function of radius.
- `SchwarzschildAdSConstants.sqrt_three_div_le_hawkingTemperature` : the minimum temperature.
- `SchwarzschildAdSConstants.strictAntiOn_hawkingTemperature` : the small black hole branch.
- `SchwarzschildAdSConstants.strictMonoOn_hawkingTemperature` : the large black hole branch.
- `SchwarzschildAdSConstants.hawkingTemperature_adsRadius` : the temperature at `rh = L`.

## iii. Table of contents

- A. Hawking temperature
- B. Minimum temperature
- C. Small and large black holes
- D. Temperature at the anti-de Sitter radius

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (16) in four dimensions,
  https://arxiv.org/html/2009.00291v4#S3.E16. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

open Real

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

/-!

## A. Hawking temperature

-/

/-- The Hawking temperature of the Schwarzschild–anti-de Sitter black hole with horizon radius
`rh`, given by the slope of its metric function at the horizon divided by `4π`. -/
noncomputable def hawkingTemperature (rh : ℝ) : ℝ :=
  deriv (B.metricFunction (B.horizonMass rh)) rh / (4 * π)

/-- The Hawking temperature of a Schwarzschild–anti-de Sitter black hole in terms of its horizon
radius. -/
lemma hawkingTemperature_eq {rh : ℝ} (h : rh ≠ 0) :
    B.hawkingTemperature rh = (1 + 3 * rh ^ 2 / B.adsRadius ^ 2) / (4 * π * rh) := by
  have hG := B.gravitationalConstant_pos.ne'
  rw [hawkingTemperature, (B.hasDerivAt_metricFunction _ h).deriv, horizonMass_def]
  field_simp
  ring

lemma hawkingTemperature_pos {rh : ℝ} (h : 0 < rh) : 0 < B.hawkingTemperature rh := by
  rw [B.hawkingTemperature_eq h.ne']
  positivity

lemma hasStrictDerivAt_hawkingTemperature {rh : ℝ} (h : rh ≠ 0) :
    HasStrictDerivAt B.hawkingTemperature
      ((3 * rh ^ 2 / B.adsRadius ^ 2 - 1) / (4 * π * rh ^ 2)) rh := by
  have hformula := ((((hasStrictDerivAt_pow 2 rh).const_mul 3).div_const
    (B.adsRadius ^ 2)).const_add 1).div ((hasStrictDerivAt_id rh).const_mul (4 * π))
    (mul_ne_zero (by positivity) h)
  refine (hformula.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [eventually_ne_nhds h] with r hr
    simp [B.hawkingTemperature_eq hr]
  · have := B.adsRadius_pos.ne'
    simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    field_simp
    ring

/-!

## B. Minimum temperature

-/

lemma hawkingTemperature_sub_sqrt_three_div {rh : ℝ} (h : rh ≠ 0) :
    B.hawkingTemperature rh - √3 / (2 * π * B.adsRadius) =
      (√3 * rh - B.adsRadius) ^ 2 / (4 * π * rh * B.adsRadius ^ 2) := by
  have := B.adsRadius_pos.ne'
  rw [B.hawkingTemperature_eq h]
  field_simp
  ring_nf
  rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- No Schwarzschild–anti-de Sitter black hole is colder than `√3` over `2π` times the
anti-de Sitter radius. -/
lemma sqrt_three_div_le_hawkingTemperature {rh : ℝ} (h : 0 < rh) :
    √3 / (2 * π * B.adsRadius) ≤ B.hawkingTemperature rh := by
  rw [← sub_nonneg, B.hawkingTemperature_sub_sqrt_three_div h.ne']
  positivity

/-- A Schwarzschild–anti-de Sitter black hole has the lowest possible Hawking temperature exactly
when its horizon radius is the anti-de Sitter radius divided by `√3`. -/
lemma hawkingTemperature_eq_sqrt_three_div_iff {rh : ℝ} (h : 0 < rh) :
    B.hawkingTemperature rh = √3 / (2 * π * B.adsRadius) ↔ rh = B.adsRadius / √3 := by
  have := B.adsRadius_pos.ne'
  rw [← sub_eq_zero, B.hawkingTemperature_sub_sqrt_three_div h.ne', div_eq_zero_iff,
    or_iff_left (by positivity), sq_eq_zero_iff, sub_eq_zero,
    eq_div_iff (by positivity), mul_comm]

/-!

## C. Small and large black holes

-/

/-- The Hawking temperature of a Schwarzschild–anti-de Sitter black hole falls as its horizon
grows exactly when the horizon radius is below the anti-de Sitter radius divided by `√3`. -/
lemma deriv_hawkingTemperature_neg_iff {rh : ℝ} (h : 0 < rh) :
    deriv B.hawkingTemperature rh < 0 ↔ rh < B.adsRadius / √3 := by
  have hL := B.adsRadius_pos
  rw [(B.hasStrictDerivAt_hawkingTemperature h.ne').hasDerivAt.deriv,
    div_lt_iff₀ (by positivity), zero_mul, sub_neg, div_lt_one (by positivity),
    lt_div_iff₀ (by positivity), ← pow_lt_pow_iff_left₀ (by positivity) hL.le two_ne_zero,
    mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm]

/-- The Hawking temperature of a Schwarzschild–anti-de Sitter black hole rises as its horizon
grows exactly when the horizon radius is above the anti-de Sitter radius divided by `√3`. -/
lemma deriv_hawkingTemperature_pos_iff {rh : ℝ} (h : 0 < rh) :
    0 < deriv B.hawkingTemperature rh ↔ B.adsRadius / √3 < rh := by
  have hL := B.adsRadius_pos
  rw [(B.hasStrictDerivAt_hawkingTemperature h.ne').hasDerivAt.deriv,
    lt_div_iff₀ (by positivity), zero_mul, sub_pos, one_lt_div (by positivity),
    div_lt_iff₀ (by positivity), ← pow_lt_pow_iff_left₀ hL.le (by positivity) two_ne_zero,
    mul_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm]

/-- The Hawking temperature of a Schwarzschild–anti-de Sitter black hole is stationary in its
horizon radius exactly when the radius is the anti-de Sitter radius divided by `√3`. -/
lemma deriv_hawkingTemperature_eq_zero_iff {rh : ℝ} (h : 0 < rh) :
    deriv B.hawkingTemperature rh = 0 ↔ rh = B.adsRadius / √3 := by
  have hL := B.adsRadius_pos
  rw [(B.hasStrictDerivAt_hawkingTemperature h.ne').hasDerivAt.deriv, div_eq_zero_iff,
    or_iff_left (by positivity), sub_eq_zero, div_eq_one_iff_eq (by positivity),
    eq_div_iff (by positivity), ← sq_eq_sq₀ (by positivity) hL.le, mul_pow,
    sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), mul_comm]

/-- The Hawking temperature of a Schwarzschild–anti-de Sitter black hole no larger than the one
of minimum temperature strictly decreases with the horizon radius. -/
lemma strictAntiOn_hawkingTemperature :
    StrictAntiOn B.hawkingTemperature (Set.Ioc 0 (B.adsRadius / √3)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc _ _) (fun r hr =>
    (B.hasStrictDerivAt_hawkingTemperature
      hr.1.ne').hasDerivAt.continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ioc] at hr
  exact (B.deriv_hawkingTemperature_neg_iff hr.1).2 hr.2

/-- The Hawking temperature of a Schwarzschild–anti-de Sitter black hole no smaller than the one
of minimum temperature strictly increases with the horizon radius. -/
lemma strictMonoOn_hawkingTemperature :
    StrictMonoOn B.hawkingTemperature (Set.Ici (B.adsRadius / √3)) := by
  have hL := B.adsRadius_pos
  have hmin : 0 < B.adsRadius / √3 := by positivity
  refine strictMonoOn_of_deriv_pos (convex_Ici _) (fun r hr =>
    (B.hasStrictDerivAt_hawkingTemperature
      (hmin.trans_le hr).ne').hasDerivAt.continuousAt.continuousWithinAt) fun r hr => ?_
  rw [interior_Ici, Set.mem_Ioi] at hr
  exact (B.deriv_hawkingTemperature_pos_iff (hmin.trans hr)).2 hr

/-!

## D. Temperature at the anti-de Sitter radius

-/

/-- The Schwarzschild–anti-de Sitter black hole whose horizon radius equals the anti-de Sitter
radius has Hawking temperature one over `π` times that radius. -/
lemma hawkingTemperature_adsRadius :
    B.hawkingTemperature B.adsRadius = 1 / (π * B.adsRadius) := by
  have := B.adsRadius_pos.ne'
  rw [B.hawkingTemperature_eq this]
  field_simp
  ring

end SchwarzschildAdSConstants
