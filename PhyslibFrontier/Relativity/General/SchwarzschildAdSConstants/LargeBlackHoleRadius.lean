/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.HawkingTemperature
/-!

# Horizon radius of the large Schwarzschild–anti-de Sitter black hole

## i. Overview

At a Hawking temperature `T` above the minimum Hawking temperature of Schwarzschild–anti-de Sitter
black holes there are two such black holes. The larger one has horizon radius
`L (2πLT + √(4π²L²T² − 3))/3`, where `L` is the anti-de Sitter radius. At the minimum temperature
the two coincide.

## ii. Key results

- `SchwarzschildAdSConstants.largeBlackHoleRadius` : the horizon radius at a given temperature.
- `SchwarzschildAdSConstants.hawkingTemperature_largeBlackHoleRadius` : it has that temperature.
- `SchwarzschildAdSConstants.adsRadius_lt_largeBlackHoleRadius` : it exceeds `L` above the
  temperature `1/(πL)`.

## iii. Table of contents

- A. Horizon radius of the large black hole

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (16), solved here for the horizon radius in four dimensions,
  https://arxiv.org/html/2009.00291v4#S3.E16. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

open Real

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

/-!

## A. Horizon radius of the large black hole

-/

/-- The horizon radius of the large Schwarzschild–anti-de Sitter black hole at Hawking temperature
`T`. Below the minimum Hawking temperature of these black holes there is no such black hole, and the
value is not physical. -/
noncomputable def largeBlackHoleRadius (T : ℝ) : ℝ :=
  B.adsRadius * (2 * π * B.adsRadius * T +
    √(4 * π ^ 2 * B.adsRadius ^ 2 * T ^ 2 - 3)) / 3

lemma largeBlackHoleRadius_def (T : ℝ) : B.largeBlackHoleRadius T =
    B.adsRadius * (2 * π * B.adsRadius * T +
      √(4 * π ^ 2 * B.adsRadius ^ 2 * T ^ 2 - 3)) / 3 := rfl

/-- At any Hawking temperature no lower than the minimum Hawking temperature of
Schwarzschild–anti-de Sitter black holes, the large Schwarzschild–anti-de Sitter black hole is no
smaller than the one of minimum temperature. -/
lemma adsRadius_div_sqrt_three_le_largeBlackHoleRadius {T : ℝ}
    (hT : √3 / (2 * π * B.adsRadius) ≤ T) :
    B.adsRadius / √3 ≤ B.largeBlackHoleRadius T := by
  have hL := B.adsRadius_pos
  rw [div_le_iff₀ (by positivity)] at hT
  have h : √3 ≤ 2 * π * B.adsRadius * T +
      √(4 * π ^ 2 * B.adsRadius ^ 2 * T ^ 2 - 3) :=
    le_add_of_le_of_nonneg (by linear_combination hT) (sqrt_nonneg _)
  rw [largeBlackHoleRadius_def, div_le_iff₀ (by positivity)]
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hL.le) zero_le_three)
    (sqrt_nonneg 3))
  rw [div_mul_eq_mul_div, mul_assoc, mul_self_sqrt zero_le_three]
  ring

/-- The large Schwarzschild–anti-de Sitter black hole at a temperature no lower than the minimum
Hawking temperature of these black holes has that Hawking temperature. -/
lemma hawkingTemperature_largeBlackHoleRadius {T : ℝ}
    (hT : √3 / (2 * π * B.adsRadius) ≤ T) :
    B.hawkingTemperature (B.largeBlackHoleRadius T) = T := by
  have hL := B.adsRadius_pos
  have hr : 0 < B.largeBlackHoleRadius T :=
    lt_of_lt_of_le (by positivity) (B.adsRadius_div_sqrt_three_le_largeBlackHoleRadius hT)
  rw [B.hawkingTemperature_eq hr.ne', div_eq_iff (by positivity), largeBlackHoleRadius_def]
  rw [div_le_iff₀ (by positivity)] at hT
  have hsq : 3 ≤ 4 * π ^ 2 * B.adsRadius ^ 2 * T ^ 2 := by
    have := pow_le_pow_left₀ (sqrt_nonneg 3) hT 2
    rw [sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at this
    linear_combination this
  have hs := sq_sqrt (sub_nonneg.2 hsq)
  generalize √(4 * π ^ 2 * B.adsRadius ^ 2 * T ^ 2 - 3) = s at hs ⊢
  field_simp
  linear_combination hs

/-- Above the temperature `1/(πL)`, where `L` is the anti-de Sitter radius, the horizon radius of
the large Schwarzschild–anti-de Sitter black hole at that temperature exceeds `L`. -/
lemma adsRadius_lt_largeBlackHoleRadius {T : ℝ} (hT : 1 / (π * B.adsRadius) < T) :
    B.adsRadius < B.largeBlackHoleRadius T := by
  have hL := B.adsRadius_pos
  rw [div_lt_iff₀ (by positivity)] at hT
  have h2 : 2 < 2 * π * B.adsRadius * T := by linear_combination 2 * hT
  have h1 : 1 ≤ √(4 * π ^ 2 * B.adsRadius ^ 2 * T ^ 2 - 3) := by
    rw [one_le_sqrt]
    linear_combination pow_le_pow_left₀ zero_le_two h2.le 2
  rw [largeBlackHoleRadius_def, lt_div_iff₀ three_pos]
  exact mul_lt_mul_of_pos_left (by linarith) hL

end SchwarzschildAdSConstants
