/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.HawkingTemperature
/-!

# Heat capacity of a Schwarzschild–anti-de Sitter black hole

## i. Overview

The energy of the black hole is its mass. The heat capacity `dE/dT` is the ratio of the rates at
which the mass and the Hawking temperature change with the horizon radius. Small black holes have
negative heat capacity and large ones positive heat capacity. The two branches meet at the radius
`L/√3` of minimum temperature, where `L` is the anti-de Sitter radius. There the heat capacity
diverges, and the Lean definition takes the value zero.

## ii. Key results

- `SchwarzschildAdSConstants.exists_hasDerivAt_heatCapacity` : the capacity is `dE/dT`.
- `SchwarzschildAdSConstants.heatCapacity_neg` : small black holes.
- `SchwarzschildAdSConstants.heatCapacity_pos` : large black holes.

## iii. Table of contents

- A. Heat capacity

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (16) and the mass as the enthalpy below it,
  https://arxiv.org/html/2009.00291v4#S3.E16. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

open Real Filter Topology

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

/-!

## A. Heat capacity

-/

/-- The heat capacity of the Schwarzschild–anti-de Sitter black hole with horizon radius `rh`. -/
noncomputable def heatCapacity (rh : ℝ) : ℝ :=
  deriv B.horizonMass rh / deriv B.hawkingTemperature rh

lemma heatCapacity_eq {rh : ℝ} (h : rh ≠ 0) :
    B.heatCapacity rh = 2 * π * rh ^ 2 * (1 + 3 * rh ^ 2 / B.adsRadius ^ 2) /
      (B.gravitationalConstant * (3 * rh ^ 2 / B.adsRadius ^ 2 - 1)) := by
  have := B.gravitationalConstant_pos.ne'
  rw [heatCapacity, (B.hasDerivAt_horizonMass rh).deriv,
    (B.hasStrictDerivAt_hawkingTemperature h).hasDerivAt.deriv]
  field_simp
  ring

/-- Away from the minimum temperature, the heat capacity of a Schwarzschild–anti-de Sitter black
hole is the rate of change of its mass with its Hawking temperature. -/
lemma exists_hasDerivAt_heatCapacity {rh : ℝ} (h : 0 < rh)
    (hmin : rh ≠ B.adsRadius / √3) :
    ∃ E : ℝ → ℝ, (∀ᶠ r in 𝓝 rh, E (B.hawkingTemperature r) = B.horizonMass r) ∧
      HasDerivAt E (B.heatCapacity rh) (B.hawkingTemperature rh) := by
  have hT := B.hasStrictDerivAt_hawkingTemperature h.ne'
  have hne : (3 * rh ^ 2 / B.adsRadius ^ 2 - 1) / (4 * π * rh ^ 2) ≠ 0 := by
    have := (B.deriv_hawkingTemperature_eq_zero_iff h).not.2 hmin
    rwa [hT.hasDerivAt.deriv] at this
  have hinv := (hT.hasStrictFDerivAt_equiv hne).eventually_left_inverse
  refine ⟨B.horizonMass ∘ hT.localInverse _ _ _ hne, ?_, ?_⟩
  · filter_upwards [hinv] with r hr
    exact congrArg B.horizonMass hr
  · have hmass : HasDerivAt B.horizonMass (deriv B.horizonMass rh)
        (hT.localInverse _ _ _ hne (B.hawkingTemperature rh)) := by
      rw [show hT.localInverse _ _ _ hne (B.hawkingTemperature rh) = rh from hinv.self_of_nhds]
      exact (B.hasDerivAt_horizonMass rh).differentiableAt.hasDerivAt
    have hC : B.heatCapacity rh = deriv B.horizonMass rh *
        ((3 * rh ^ 2 / B.adsRadius ^ 2 - 1) / (4 * π * rh ^ 2))⁻¹ := by
      rw [heatCapacity, hT.hasDerivAt.deriv, div_eq_mul_inv]
    rw [hC]
    exact hmass.comp _ (hT.to_localInverse hne).hasDerivAt

/-- A Schwarzschild–anti-de Sitter black hole smaller than the one of minimum temperature has
negative heat capacity. -/
lemma heatCapacity_neg {rh : ℝ} (h : 0 < rh) (hsmall : rh < B.adsRadius / √3) :
    B.heatCapacity rh < 0 := by
  exact div_neg_of_pos_of_neg (B.deriv_horizonMass_pos rh)
    ((B.deriv_hawkingTemperature_neg_iff h).2 hsmall)

/-- A Schwarzschild–anti-de Sitter black hole larger than the one of minimum temperature has
positive heat capacity. -/
lemma heatCapacity_pos {rh : ℝ} (hlarge : B.adsRadius / √3 < rh) :
    0 < B.heatCapacity rh := by
  have hL := B.adsRadius_pos
  have h : 0 < rh := lt_trans (by positivity) hlarge
  exact div_pos (B.deriv_horizonMass_pos rh) ((B.deriv_hawkingTemperature_pos_iff h).2 hlarge)

end SchwarzschildAdSConstants
