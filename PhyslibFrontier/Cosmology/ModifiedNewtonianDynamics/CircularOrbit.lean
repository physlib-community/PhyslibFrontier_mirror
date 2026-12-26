/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Cosmology.ModifiedNewtonianDynamics.Basic
public import Physlib.SpaceAndTime.Time.Derivatives
/-!

# Circular orbits in modified Newtonian dynamics

## i. Overview

A test body on a circular orbit stays at a constant distance `r` from the point mass `M` and
moves by Milgrom's law. Its position relative to the point mass is a trajectory `x`, with
velocity `∂ₜ x` and acceleration `∂ₜ (∂ₜ x)`.

The constant distance makes the velocity perpendicular to the position. The acceleration is
then centripetal, with magnitude `a = v² / r` for the speed `v`. Milgrom's law becomes
`μ(a / a₀) v² = G M / r`.

For `μ = 1` this is the Newtonian `v² = G M / r`, a speed that falls with the radius. In the
deep-MOND regime `μ(a / a₀) = a / a₀` it is `v⁴ = G M a₀`. The speed is the same at every radius,
so the rotation curve is flat.

## ii. Key results

- `ModifiedNewtonianDynamics.IsCircularOrbit` : a trajectory is a circular orbit.
- `IsCircularOrbit.norm_deriv_deriv` : the acceleration has magnitude `v² / r`.
- `IsCircularOrbit.norm_deriv_sq_of_isNewtonianRegime` : for `μ = 1`, `v² = G M / r`.
- `IsCircularOrbit.norm_deriv_pow_four_of_isDeepMONDRegime` : in the deep-MOND regime,
  `v⁴ = G M a₀`.
- `IsCircularOrbit.norm_deriv_eq_of_isDeepMONDRegime` : the deep-MOND speed is the same at all
  radii.

## iii. Table of contents

- A. Circular orbits
- B. The centripetal acceleration
- C. The Newtonian and deep-MOND speeds

## iv. References

* M. Milgrom, A modification of the Newtonian dynamics as a possible alternative to the hidden
  mass hypothesis, Astrophys. J. 270 (1983), 365–370, abstract and Section II, pp. 366–368
  (original formulation of modified Newtonian dynamics and the asymptotic flat rotation curve
  `v⁴ = G M a₀`), <https://adsabs.harvard.edu/full/1983ApJ...270..365M/0000366.000.html>.
  [ref: milgrom_1983]
* B. Famaey and S. McGaugh, Modified Newtonian Dynamics (MOND): Observational Phenomenology and
  Relativistic Extensions, Section 5.1, equations (4) to (6) (circular orbits at accelerations far
  below `a₀`, with `v⁴ = G M a₀` and a speed independent of the radius).
  <https://ar5iv.labs.arxiv.org/html/1112.3960#S5.SS1>. [ref: famaey_mcgaugh_2012]

-/

@[expose] public section

namespace Cosmology.ModifiedNewtonianDynamics

open Time

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!

## A. Circular orbits

-/

/-- The trajectory `x`, the position of a test body relative to the point mass, is a circular
  orbit of radius `r`. The body stays at the distance `r` from the point mass, and its
  acceleration obeys Milgrom's law with the Newtonian acceleration of the point mass. -/
structure IsCircularOrbit (T : ModifiedNewtonianDynamics) (r : ℝ) (x : Time → E) : Prop where
  /-- The radius of the orbit is positive. -/
  radius_pos : 0 < r
  /-- The trajectory is twice continuously differentiable. -/
  contDiff : ContDiff ℝ 2 x
  /-- The body stays at the distance `r` from the point mass. -/
  norm_eq_radius : ∀ t, ‖x t‖ = r
  /-- The acceleration of the body obeys Milgrom's law with the Newtonian acceleration. -/
  milgromLaw : ∀ t, T.MilgromLaw (∂ₜ (∂ₜ x) t) (T.newtonianAcceleration (x t))

namespace IsCircularOrbit

variable {T : ModifiedNewtonianDynamics} {r : ℝ} {x : Time → E}

/-!

## B. The centripetal acceleration

-/

/-- On a circular orbit the velocity is perpendicular to the position. -/
lemma inner_deriv (h : T.IsCircularOrbit r x) (t : Time) : inner ℝ (x t) (∂ₜ x t) = 0 := by
  have hx : DifferentiableAt ℝ x t := h.contDiff.differentiable (by simp) t
  have hd := deriv_inner hx hx
  simp only [real_inner_self_eq_norm_sq, h.norm_eq_radius, Time.deriv_const] at hd
  rw [real_inner_comm] at hd
  linarith

/-- On a circular orbit the component of the acceleration along the position is fixed by the
  speed. -/
lemma inner_deriv_deriv (h : T.IsCircularOrbit r x) (t : Time) :
    inner ℝ (x t) (∂ₜ (∂ₜ x) t) = -‖∂ₜ x t‖ ^ 2 := by
  have hd := deriv_inner (h.contDiff.differentiable (by simp) t)
    (deriv_differentiable_of_contDiff_two x h.contDiff t)
  simp only [h.inner_deriv, Time.deriv_const, real_inner_self_eq_norm_sq] at hd
  linarith

/-- The speed of a circular orbit is fixed by the radius and the value of the interpolating
  function at the acceleration of the body. -/
lemma interpolatingFunction_mul_norm_deriv_sq (h : T.IsCircularOrbit r x) (t : Time) :
    T.interpolatingFunction (‖∂ₜ (∂ₜ x) t‖ / T.accelerationConstant) * ‖∂ₜ x t‖ ^ 2 =
      T.gravitationalConstant * T.centralMass / r := by
  have hi := congrArg (inner ℝ (x t)) (T.milgromLaw_iff.mp (h.milgromLaw t))
  rw [inner_smul_right, h.inner_deriv_deriv, inner_newtonianAcceleration,
    h.norm_eq_radius] at hi
  linarith

/-- The acceleration of a test body on a circular orbit has the centripetal magnitude, the
  square of the speed divided by the radius. -/
lemma norm_deriv_deriv (h : T.IsCircularOrbit r x) (t : Time) :
    ‖∂ₜ (∂ₜ x) t‖ = ‖∂ₜ x t‖ ^ 2 / r := by
  have hr := h.radius_pos
  have hGM := mul_pos T.gravitationalConstant_pos T.centralMass_pos
  have hs := h.interpolatingFunction_mul_norm_deriv_sq t
  have hn := congrArg norm (T.milgromLaw_iff.mp (h.milgromLaw t))
  rw [norm_smul, norm_newtonianAcceleration, h.norm_eq_radius, Real.norm_eq_abs] at hn
  have hμ : 0 < T.interpolatingFunction (‖∂ₜ (∂ₜ x) t‖ / T.accelerationConstant) :=
    pos_of_mul_pos_left (hs ▸ div_pos hGM hr) (sq_nonneg _)
  rw [abs_of_pos hμ] at hn
  apply mul_left_cancel₀ hμ.ne'
  rw [hn, ← mul_div_assoc, hs]
  field_simp

/-!

## C. The Newtonian and deep-MOND speeds

-/

/-- In the Newtonian regime the squared speed of a circular orbit is inversely proportional
  to the radius. -/
lemma norm_deriv_sq_of_isNewtonianRegime (h : T.IsCircularOrbit r x) {t : Time}
    (hμ : T.IsNewtonianRegime (∂ₜ (∂ₜ x) t)) :
    ‖∂ₜ x t‖ ^ 2 = T.gravitationalConstant * T.centralMass / r := by
  rw [← h.interpolatingFunction_mul_norm_deriv_sq t, T.isNewtonianRegime_iff.mp hμ, one_mul]

/-- In the deep-MOND regime the fourth power of the speed of a circular orbit is fixed by the
  central mass and the acceleration constant alone (Milgrom 1983; Famaey and McGaugh, equation
  (6)). -/
lemma norm_deriv_pow_four_of_isDeepMONDRegime (h : T.IsCircularOrbit r x) {t : Time}
    (hμ : T.IsDeepMONDRegime (∂ₜ (∂ₜ x) t)) :
    ‖∂ₜ x t‖ ^ 4 =
      T.gravitationalConstant * T.centralMass * T.accelerationConstant := by
  have hr := h.radius_pos
  have ha := T.accelerationConstant_pos
  have hs := h.interpolatingFunction_mul_norm_deriv_sq t
  rw [T.isDeepMONDRegime_iff.mp hμ, h.norm_deriv_deriv] at hs
  field_simp at hs
  linarith

/-- In the deep-MOND regime the rotation curve is flat, that is, test bodies on circular orbits
  of radii `r` and `r'` have the same speed (Milgrom 1983). -/
lemma norm_deriv_eq_of_isDeepMONDRegime {r' : ℝ} {x' : Time → E} (h : T.IsCircularOrbit r x)
    (h' : T.IsCircularOrbit r' x') {t t' : Time}
    (hμ : T.IsDeepMONDRegime (∂ₜ (∂ₜ x) t))
    (hμ' : T.IsDeepMONDRegime (∂ₜ (∂ₜ x') t')) :
    ‖∂ₜ x t‖ = ‖∂ₜ x' t'‖ := by
  rw [← pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) four_ne_zero,
    h.norm_deriv_pow_four_of_isDeepMONDRegime hμ, h'.norm_deriv_pow_four_of_isDeepMONDRegime hμ']

end IsCircularOrbit

end Cosmology.ModifiedNewtonianDynamics
