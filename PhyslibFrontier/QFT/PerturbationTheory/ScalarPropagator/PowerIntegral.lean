/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.SchwingerKernel
/-!

# Loop momentum integral of a scalar propagator power

## i. Overview

The momentum integral before normalising the loop measure contains a factor of
π to half the dimension from the Gaussian integral.

## ii. Key results

- `integral_scalarPropagator_pow_mul_Gamma` evaluates the integral with its gamma factor.
- `integrable_scalarPropagator_pow` gives absolute convergence.

## iii. Table of contents

- A. Momentum integral and convergence

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.2, Schwinger representation.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace FeynmanParametrisation

/-!

## A. Momentum integral and convergence

-/

variable {d n : ℕ} {Δ : ℝ}

/-- When the dimension is less than twice the propagator power, multiplying the momentum
integral of the massive scalar propagator power by the gamma function of that power gives
π raised to half the dimension times a power of the squared mass and a single gamma factor. -/
lemma integral_scalarPropagator_pow_mul_Gamma (hd : d < 2 * n) (hΔ : 0 < Δ) :
    (∫ ℓ : EuclideanSpace ℝ (Fin d), scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ n) * Gamma n =
      π ^ ((d : ℝ) / 2) * ((1 / Δ) ^ ((n : ℝ) - d / 2) * Gamma (n - d / 2)) := by
  have hn : 0 < n := by omega
  rw [← integral_integral_momentum_schwingerKernel hd hΔ,
    integral_integral_swap (integrable_schwingerKernel hd hΔ), ← integral_mul_const]
  simp_rw [integral_schwingerKernel hn hΔ]

/-- For positive squared mass, the scalar propagator power is integrable over loop momentum
when the dimension is less than twice the propagator power. -/
lemma integrable_scalarPropagator_pow (hd : d < 2 * n) (hΔ : 0 < Δ) :
    Integrable (fun ℓ : EuclideanSpace ℝ (Fin d) => scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ n) := by
  by_contra h
  have he := integral_scalarPropagator_pow_mul_Gamma hd hΔ
  rw [integral_undef h, zero_mul] at he
  have hp := schwingerGammaArgument_pos hd
  have hg := Gamma_pos_of_pos hp
  rw [schwingerGammaArgument_eq] at hg
  exact (ne_of_gt (by positivity)) he.symm

end FeynmanParametrisation
