/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.Entropy
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.LargeBlackHoleRadius
/-!

# Free energy and the Hawking–Page phase transition

## i. Overview

The free energy of a Schwarzschild–anti-de Sitter black hole is `F = M − TS`, where `M` is its
mass, `T` its Hawking temperature and `S` its Bekenstein–Hawking entropy. It is measured relative
to thermal anti-de Sitter space. Thermal anti-de Sitter space is anti-de Sitter space without a
black hole, filled with thermal radiation. Its free energy is taken to be zero. At a given
temperature the phase with the lower free energy is the preferred one.

In terms of the horizon radius `rh`, `F = rh (1 − rh²/L²)/(4G)`, where `L` is the anti-de Sitter
radius and `G` is Newton's constant. The Hawking–Page phase transition is at `rh = L`, at
temperature `T = 1/(πL)`. Below this temperature every black hole has positive free energy, so
thermal anti-de Sitter space is preferred. Above it there is a black hole with negative free
energy.

## ii. Key results

- `SchwarzschildAdSConstants.freeEnergy_eq` : the free energy as a function of radius.
- `SchwarzschildAdSConstants.freeEnergy_eq_zero_iff` : the transition radius.
- `SchwarzschildAdSConstants.freeEnergy_pos_of_hawkingTemperature_lt` : below the transition.
- `SchwarzschildAdSConstants.exists_freeEnergy_neg` : above the transition.
- `SchwarzschildAdSConstants.freeEnergy_neg_iff_lt_hawkingTemperature` : the large black hole
  branch.

## iii. Table of contents

- A. Free energy
- B. Sign of the free energy
- C. Hawking–Page phase transition

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (18) for the free energy, in four dimensions with `G = 1`,
  https://arxiv.org/html/2009.00291v4#S3.E18. [ref: xu_wu_yang2021_ads_black_hole]
* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (21) for the transition temperature in terms of the pressure,
  https://arxiv.org/html/2009.00291v4#S3.E21. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

open Real

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

/-!

## A. Free energy

-/

/-- The free energy of the Schwarzschild–anti-de Sitter black hole with horizon radius `rh`,
measured relative to thermal anti-de Sitter space. It is the mass minus the Hawking temperature
times the Bekenstein–Hawking entropy. -/
noncomputable def freeEnergy (rh : ℝ) : ℝ :=
  B.horizonMass rh - B.hawkingTemperature rh * B.entropy rh

lemma freeEnergy_def (rh : ℝ) : B.freeEnergy rh =
    B.horizonMass rh - B.hawkingTemperature rh * B.entropy rh := rfl

/-- The free energy of a Schwarzschild–anti-de Sitter black hole relative to thermal
anti-de Sitter space in terms of its horizon radius. -/
lemma freeEnergy_eq {rh : ℝ} (h : rh ≠ 0) :
    B.freeEnergy rh =
      rh * (1 - rh ^ 2 / B.adsRadius ^ 2) / (4 * B.gravitationalConstant) := by
  have := B.gravitationalConstant_pos.ne'
  rw [freeEnergy_def, horizonMass_def, B.hawkingTemperature_eq h, entropy_def]
  field_simp
  ring

/-!

## B. Sign of the free energy

-/

/-- A Schwarzschild–anti-de Sitter black hole has positive free energy exactly when its horizon
radius is smaller than the anti-de Sitter radius. -/
lemma freeEnergy_pos_iff {rh : ℝ} (h : 0 < rh) : 0 < B.freeEnergy rh ↔ rh < B.adsRadius := by
  have hL := B.adsRadius_pos
  have hG := B.gravitationalConstant_pos
  rw [B.freeEnergy_eq h.ne', div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left h,
    sub_pos, div_lt_one (by positivity), pow_lt_pow_iff_left₀ h.le hL.le two_ne_zero]

/-- A Schwarzschild–anti-de Sitter black hole has negative free energy exactly when its horizon
radius is larger than the anti-de Sitter radius. -/
lemma freeEnergy_neg_iff {rh : ℝ} (h : 0 < rh) : B.freeEnergy rh < 0 ↔ B.adsRadius < rh := by
  have hL := B.adsRadius_pos
  have hG := B.gravitationalConstant_pos
  rw [B.freeEnergy_eq h.ne', div_lt_iff₀ (by positivity), zero_mul,
    ← neg_pos, ← mul_neg, mul_pos_iff_of_pos_left h, neg_pos, sub_neg,
    one_lt_div (by positivity), pow_lt_pow_iff_left₀ hL.le h.le two_ne_zero]

/-- A Schwarzschild–anti-de Sitter black hole has the same free energy as thermal anti-de Sitter
space exactly when its horizon radius is the anti-de Sitter radius. -/
lemma freeEnergy_eq_zero_iff {rh : ℝ} (h : 0 < rh) :
    B.freeEnergy rh = 0 ↔ rh = B.adsRadius := by
  have hL := B.adsRadius_pos
  have hG := B.gravitationalConstant_pos
  rw [B.freeEnergy_eq h.ne', div_eq_zero_iff, or_iff_left (by positivity), mul_eq_zero,
    or_iff_right h.ne', sub_eq_zero, eq_comm, div_eq_one_iff_eq (by positivity),
    sq_eq_sq₀ h.le hL.le]

/-!

## C. Hawking–Page phase transition

-/

/-- A Schwarzschild–anti-de Sitter black hole no smaller than the one of minimum temperature has
negative free energy exactly when its Hawking temperature is above the Hawking–Page temperature
`1/(πL)`, where `L` is the anti-de Sitter radius. -/
lemma freeEnergy_neg_iff_lt_hawkingTemperature {rh : ℝ} (h : B.adsRadius / √3 ≤ rh) :
    B.freeEnergy rh < 0 ↔ 1 / (π * B.adsRadius) < B.hawkingTemperature rh := by
  have hL := B.adsRadius_pos
  have hrh : 0 < rh := lt_of_lt_of_le (by positivity) h
  rw [B.freeEnergy_neg_iff hrh, ← B.hawkingTemperature_adsRadius,
    B.strictMonoOn_hawkingTemperature.lt_iff_lt
      B.adsRadius_div_sqrt_three_lt_adsRadius.le h]

/-- Below the Hawking–Page temperature `1/(πL)`, where `L` is the anti-de Sitter radius, every
Schwarzschild–anti-de Sitter black hole has a higher free energy than thermal anti-de Sitter
space. -/
lemma freeEnergy_pos_of_hawkingTemperature_lt {rh : ℝ} (h : 0 < rh)
    (hT : B.hawkingTemperature rh < 1 / (π * B.adsRadius)) : 0 < B.freeEnergy rh := by
  rw [B.freeEnergy_pos_iff h]
  by_contra! hle
  have hmin := B.adsRadius_div_sqrt_three_lt_adsRadius.le
  rw [← B.hawkingTemperature_adsRadius] at hT
  exact hT.not_ge ((B.strictMonoOn_hawkingTemperature.le_iff_le hmin (hmin.trans hle)).2 hle)

/-- At any temperature above the Hawking–Page temperature `1/(πL)`, where `L` is the anti-de Sitter
radius, there is a Schwarzschild–anti-de Sitter black hole at that temperature with a lower free
energy than thermal anti-de Sitter space. -/
lemma exists_freeEnergy_neg {T : ℝ} (hT : 1 / (π * B.adsRadius) < T) :
    ∃ rh, 0 < rh ∧ B.hawkingTemperature rh = T ∧ B.freeEnergy rh < 0 := by
  have hL := B.adsRadius_pos
  have hmin : √3 / (2 * π * B.adsRadius) ≤ T := by
    refine le_trans ?_ hT.le
    rw [← B.hawkingTemperature_adsRadius]
    exact B.sqrt_three_div_le_hawkingTemperature hL
  have hlarge := B.adsRadius_lt_largeBlackHoleRadius hT
  exact ⟨B.largeBlackHoleRadius T, hL.trans hlarge,
    B.hawkingTemperature_largeBlackHoleRadius hmin,
    (B.freeEnergy_neg_iff (hL.trans hlarge)).2 hlarge⟩

end SchwarzschildAdSConstants
