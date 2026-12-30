/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.ScalarBubble.Kernel
/-!

# Massive scalar bubble integrand

## i. Overview

The two scalar propagators combine into a squared propagator under a parameter
integral. The resulting representation gives absolute convergence of the massive
bubble below four dimensions.

## ii. Key results

- `integrand_eq_integral` combines the two propagators.
- `integrable_integrand` gives absolute convergence of the loop integral.

## iii. Table of contents

- A. Loop integrand
- B. Absolute convergence

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5, integral representations.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FeynmanParametrisation.ScalarBubble

variable (B : ScalarBubble) {d : ℕ}

/-!

## A. Loop integrand

-/

/-- Product of the massive scalar bubble’s internal propagators carrying momenta
`ℓ + p` and `ℓ`, for external momentum `p` and loop momentum `ℓ`. -/
def integrand (p ℓ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scalarPropagator (‖ℓ + p‖ ^ 2 + B.firstMassSquared) *
    scalarPropagator (‖ℓ‖ ^ 2 + B.secondMassSquared)

/-- The bubble integrand is a parameter average of a squared propagator with
shifted loop momentum. -/
lemma integrand_eq_integral (p ℓ : EuclideanSpace ℝ (Fin d)) :
    B.integrand p ℓ = ∫ x in (0 : ℝ)..1, B.kernel p x ℓ := by
  rw [integrand, scalarPropagator_mul_eq_integral
    (add_pos_of_nonneg_of_pos (sq_nonneg _) B.firstMassSquared_pos)
    (add_pos_of_nonneg_of_pos (sq_nonneg _) B.secondMassSquared_pos)]
  simp_rw [B.combinedDenominator_eq, kernel]

lemma integrand_eq_setIntegral_kernel (p ℓ : EuclideanSpace ℝ (Fin d)) :
    B.integrand p ℓ = ∫ x in Ioc (0 : ℝ) 1, B.kernel p x ℓ := by
  rw [B.integrand_eq_integral, intervalIntegral.integral_of_le zero_le_one]

/-!

## B. Absolute convergence

-/

/-- The massive scalar bubble converges absolutely below four dimensions. -/
lemma integrable_integrand (p : EuclideanSpace ℝ (Fin d)) (hd : d < 4) :
    Integrable (B.integrand p) := by
  rw [funext (B.integrand_eq_setIntegral_kernel p)]
  exact (B.integrable_kernel p hd).integral_prod_right

end FeynmanParametrisation.ScalarBubble
