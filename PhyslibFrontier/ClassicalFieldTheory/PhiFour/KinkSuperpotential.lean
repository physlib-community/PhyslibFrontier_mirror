/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.ForMathlib.Trigonometry.Tanh
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Mass
/-!

# The superpotential of the φ⁴ kink

## i. Overview

The static φ⁴ kink is linearly stable when no small perturbation of it grows exponentially in time.
This can be shown by writing its fluctuation operator as a product of two first-order operators.
Both are built from one function of position, the superpotential.

Let `m` be the mass of small oscillations about a vacuum, `x₀` the center of the kink and
`y = m (x - x₀) / 2`. The superpotential of the kink is `W = m tanh y`.

## ii. Key results

- `ScalarField.PhiFour.kinkSuperpotential` : the superpotential.

## iii. Table of contents

- A. The superpotential

## iv. References

* Wikipedia contributors, Supersymmetric quantum mechanics,
  [section "Example: the harmonic oscillator"](https://en.wikipedia.org/wiki/Supersymmetric_quantum_mechanics#Example:_the_harmonic_oscillator),
  for the notion of a superpotential. [ref: wikipedia_supersymmetric_quantum_mechanics]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Real

variable (P : PhiFour) (x₀ : ℝ)

/-!

## A. The superpotential

-/

/-- The superpotential `m tanh y` of the φ⁴ kink at the position `x`, with `y = m (x - x₀) / 2`,
where `m` is the mass of small oscillations about either vacuum and `x₀` the center of the kink. -/
def kinkSuperpotential (x : ℝ) : ℝ := P.mass * tanh (P.mass / 2 * (x - x₀))

lemma kinkSuperpotential_apply (x : ℝ) :
    P.kinkSuperpotential x₀ x = P.mass * tanh (P.mass / 2 * (x - x₀)) := rfl

lemma continuous_kinkSuperpotential : Continuous (P.kinkSuperpotential x₀) :=
  continuous_const.mul (contDiff_tanh (n := 0) |>.continuous.comp (by fun_prop))

lemma abs_kinkSuperpotential_le (x : ℝ) : |P.kinkSuperpotential x₀ x| ≤ P.mass := by
  rw [kinkSuperpotential_apply, abs_mul, abs_of_pos P.mass_pos]
  exact mul_le_of_le_one_right P.mass_pos.le (abs_tanh_lt_one _).le

lemma hasDerivAt_kinkSuperpotential (x : ℝ) : HasDerivAt (P.kinkSuperpotential x₀)
    (P.mass ^ 2 / 2 * (1 - tanh (P.mass / 2 * (x - x₀)) ^ 2)) x := by
  have hy := ((hasDerivAt_id' x).sub_const x₀).const_mul (P.mass / 2)
  convert ((hasDerivAt_tanh _).comp x hy).const_mul P.mass using 1
  · rfl
  ring

end ScalarField.PhiFour
