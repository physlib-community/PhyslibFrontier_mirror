/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildAdSConstants.HawkingTemperature
/-!

# Entropy of a Schwarzschild–anti-de Sitter black hole

## i. Overview

The Bekenstein–Hawking entropy is a quarter of the horizon area `4π rh²` divided by Newton's
constant `G`, that is `S = π rh²/G`, in natural units `c = ħ = k_B = 1`. Here `rh` is the horizon
radius. With the mass as the energy and the Hawking temperature, it satisfies the first law
`dM = T dS`.

## ii. Key results

- `SchwarzschildAdSConstants.entropy` : the Bekenstein–Hawking entropy.
- `SchwarzschildAdSConstants.strictMonoOn_entropy` : the entropy grows with the horizon radius.
- `SchwarzschildAdSConstants.deriv_horizonMass_eq_hawkingTemperature_mul_deriv_entropy` : the
  first law.

## iii. Table of contents

- A. Entropy
- B. First law

## iv. References

* Z.-M. Xu, B. Wu and W.-L. Yang, Thermodynamics curvature in phase transitions for AdS black
  hole, Section III, equation (16), in four dimensions with `G = 1`,
  https://arxiv.org/html/2009.00291v4#S3.E16. [ref: xu_wu_yang2021_ads_black_hole]

-/

@[expose] public section

open Real

namespace SchwarzschildAdSConstants

variable (B : SchwarzschildAdSConstants)

/-!

## A. Entropy

-/

/-- The Bekenstein–Hawking entropy of the Schwarzschild–anti-de Sitter black hole with horizon
radius `rh`, a quarter of the horizon area `4π rh²` divided by Newton's constant. -/
noncomputable def entropy (rh : ℝ) : ℝ :=
  π * rh ^ 2 / B.gravitationalConstant

lemma entropy_def (rh : ℝ) : B.entropy rh = π * rh ^ 2 / B.gravitationalConstant := rfl

lemma hasDerivAt_entropy (rh : ℝ) :
    HasDerivAt B.entropy (2 * π * rh / B.gravitationalConstant) rh := by
  refine (((hasDerivAt_pow 2 rh).const_mul π).div_const B.gravitationalConstant).congr_deriv ?_
  simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
  ring

/-- A Schwarzschild–anti-de Sitter black hole with a larger horizon radius has a larger
entropy. -/
lemma strictMonoOn_entropy : StrictMonoOn B.entropy (Set.Ici 0) := fun _ ha _ _ hab =>
  div_lt_div_of_pos_right
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hab ha two_ne_zero) pi_pos)
    B.gravitationalConstant_pos

/-!

## B. First law

-/

/-- A Schwarzschild–anti-de Sitter black hole satisfies the first law of black hole
thermodynamics, with the change in its mass equal to its Hawking temperature times the change in
its entropy. -/
lemma deriv_horizonMass_eq_hawkingTemperature_mul_deriv_entropy {rh : ℝ} (h : rh ≠ 0) :
    deriv B.horizonMass rh = B.hawkingTemperature rh * deriv B.entropy rh := by
  have := B.gravitationalConstant_pos.ne'
  rw [(B.hasDerivAt_horizonMass rh).deriv, (B.hasDerivAt_entropy rh).deriv,
    B.hawkingTemperature_eq h]
  field_simp
  ring

end SchwarzschildAdSConstants
