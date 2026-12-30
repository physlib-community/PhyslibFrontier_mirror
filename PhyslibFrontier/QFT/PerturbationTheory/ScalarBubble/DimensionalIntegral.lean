/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.DimensionalMasterIntegral
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarBubble.Integrand
/-!

# Dimensional regularisation of the scalar bubble

## i. Overview

The Euclidean bubble is normalised with the measure `dᵈℓ/(2π)ᵈ`. Below four
dimensions, integrating the squared propagator over momentum gives a continuous
function of the Feynman parameter, so both orders of integration converge.
We retain the external momentum squared as a scalar invariant in real dimension.
No renormalisation scale or coupling factors are included.

## ii. Key results

- `integral_integrand_eq_dimensionalIntegral` identifies the convergent momentum integral.
- `tendsto_mul_dimensionalIntegral` gives the mass-independent pole coefficient.

## iii. Table of contents

- A. Parameter representation
- B. Agreement with momentum integration
- C. Pole at four dimensions

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5, integral representations.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter Set
open scoped Topology

namespace FeynmanParametrisation.ScalarBubble

variable (B : ScalarBubble) {d : ℕ} {s x : ℝ}

/-!

## A. Parameter representation

-/

/-- Dimensionally regularised massive bubble in real dimension `D` at nonnegative
Euclidean momentum squared `s`. At gamma poles Lean returns zero rather than a
physical value. -/
def dimensionalIntegral (D s : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..1, dimensionalMasterIntegral D 2 (B.effectiveMassSquared s x)

/-!

## B. Agreement with momentum integration

-/

/-- Below four dimensions the normalised Euclidean momentum integral of the
massive bubble equals its dimensionally regularised value. -/
lemma integral_integrand_eq_dimensionalIntegral (p : EuclideanSpace ℝ (Fin d)) (hd : d < 4) :
    (∫ ℓ, B.integrand p ℓ) / (2 * π) ^ d = B.dimensionalIntegral d (‖p‖ ^ 2) := by
  rw [funext (B.integrand_eq_setIntegral_kernel p),
    ← integral_integral_swap (B.integrable_kernel p hd), dimensionalIntegral,
    intervalIntegral.integral_of_le zero_le_one, div_eq_iff (by positivity),
    ← integral_mul_const]
  exact setIntegral_congr_fun measurableSet_Ioc fun _ hx =>
    B.integral_kernel p hd (Ioc_subset_Icc_self hx)

/-!

## C. Pole at four dimensions

-/

/-- The leading pole coefficient of the massive scalar bubble near four dimensions
is independent of both internal masses and the Euclidean external momentum. -/
lemma tendsto_mul_dimensionalIntegral (hs : 0 ≤ s) :
    Tendsto (fun ε => ε * B.dimensionalIntegral (4 - 2 * ε) s)
      (𝓝[≠] 0) (𝓝 (1 / (4 * π) ^ 2)) := by
  have hg : ContinuousAt (fun ε : ℝ => Gamma (ε + 1)) 0 :=
    (hasDerivAt_Gamma_of_pos (show (0 : ℝ) < 0 + 1 by norm_num)).continuousAt.comp
      (f := fun ε : ℝ => ε + 1) (by fun_prop : ContinuousAt (fun ε : ℝ => ε + 1) 0)
  have hc : ContinuousAt (fun ε : ℝ => Gamma (ε + 1) / (4 * π) ^ (2 - ε) *
      ∫ x in (0 : ℝ)..1, B.effectiveMassSquared s x ^ (-ε)) 0 :=
    (hg.div (by fun_prop) (by positivity)).mul
      (B.continuous_integral_effectiveMassSquared_rpow hs).continuousAt
  have ht := hc.continuousWithinAt (s := {0}ᶜ) |>.tendsto
  refine Tendsto.congr' ?_ (by simpa using ht : Tendsto (fun ε : ℝ =>
    Gamma (ε + 1) / (4 * π) ^ (2 - ε) * ∫ x in (0 : ℝ)..1, B.effectiveMassSquared s x ^ (-ε))
    (𝓝[≠] 0) (𝓝 (1 / (4 * π) ^ 2)))
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [dimensionalIntegral, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun _ _ => (mul_dimensionalMasterIntegral_two hε _).symm

end FeynmanParametrisation.ScalarBubble
