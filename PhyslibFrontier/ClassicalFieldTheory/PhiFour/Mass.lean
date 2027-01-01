/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Potential
/-!

# Small oscillations in the φ⁴ theory

## i. Overview

In natural units the curvature of the potential at a vacuum gives the squared mass
of small oscillations. Both vacua have the same curvature.

## ii. Key results

- `ScalarField.PhiFour.deriv_deriv_potential_eq_mass_sq_of_potential_eq_zero`
  identifies the squared mass at either vacuum.

## iii. Table of contents

- A. Small oscillations

## iv. References

* J. Evslin, The φ⁴ Kink Mass at Two Loops,
  [p. 6, Eq. (2.6)](https://arxiv.org/pdf/2104.07991#page=6) and
  [p. 8, Eqs. (3.1)–(3.3)](https://arxiv.org/pdf/2104.07991#page=8).
  The quadratic fluctuation term contains the potential curvature. At either end
  of the kink this gives the vacuum mass squared. Evslin shifts the negative
  vacuum to zero and uses β = `P.mass / 2` for the model `P`. [ref: evslin_2021_kink]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

variable (P : PhiFour)

/-!

## A. Small oscillations

-/

/-- Mass of the linearized field about either vacuum. -/
def mass : ℝ := Real.sqrt (2 * P.coupling) * P.vacuumAmplitude

lemma mass_pos : 0 < P.mass :=
  mul_pos (Real.sqrt_pos.2 (mul_pos two_pos P.coupling_pos)) P.vacuumAmplitude_pos

lemma mass_mul_vacuumAmplitude_div_two_pos : 0 < P.mass * P.vacuumAmplitude / 2 :=
  half_pos (mul_pos P.mass_pos P.vacuumAmplitude_pos)

lemma mass_sq : P.mass ^ 2 = 2 * P.coupling * P.vacuumAmplitude ^ 2 := by
  rw [mass, mul_pow, Real.sq_sqrt (mul_pos two_pos P.coupling_pos).le]

lemma sqrt_coupling_div_two_mul_vacuumAmplitude :
    Real.sqrt (P.coupling / 2) * P.vacuumAmplitude = P.mass / 2 := by
  rw [show P.coupling / 2 = 2 * P.coupling / 2 ^ 2 by ring,
    Real.sqrt_div (mul_pos two_pos P.coupling_pos).le, Real.sqrt_sq zero_le_two, mass]
  ring

/-- The curvature at either vacuum is the squared mass of the linearized field. -/
lemma deriv_deriv_potential_eq_mass_sq_of_potential_eq_zero {φ : ℝ} (h : P.potential φ = 0) :
    deriv (deriv P.potential) φ = P.mass ^ 2 := by
  rw [(P.hasDerivAt_deriv_potential φ).deriv, P.mass_sq]
  rcases (P.potential_eq_zero_iff φ).mp h with rfl | rfl <;> ring

end ScalarField.PhiFour
