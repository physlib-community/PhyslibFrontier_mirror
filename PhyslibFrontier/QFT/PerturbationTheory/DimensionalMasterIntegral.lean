/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.PowerIntegral
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
/-!

# The Euclidean one-loop master integral

## i. Overview

Combining scalar denominators and shifting the loop momentum leaves a power of a
single propagator. Its integral converges for positive squared mass and dimension
below twice the power. The gamma function formula then defines the result in real
dimension away from poles. We use the momentum measure `dᵈℓ/(2π)ᵈ` without a
renormalisation scale.

## ii. Key results

- `integral_scalarPropagator_pow_eq_dimensionalMasterIntegral` evaluates the convergent loop.
- `tendsto_mul_dimensionalMasterIntegral_two` gives the pole coefficient for a squared line.

## iii. Table of contents

- A. Dimensional regularisation
- B. Agreement with momentum integration
- C. The pole near four dimensions

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.2, Schwinger representation.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace FeynmanParametrisation

/-!

## A. Dimensional regularisation

-/

/-- The dimensionally regularised Euclidean scalar integral in real dimension `D`
with propagator power `n` and squared mass parameter `Δ`. It is intended for positive
power and squared mass. At gamma poles Lean returns zero, not a physical value. -/
def dimensionalMasterIntegral (D : ℝ) (n : ℕ) (Δ : ℝ) : ℝ :=
  Gamma (n - D / 2) / ((4 * π) ^ (D / 2) * Gamma n) * Δ ^ (D / 2 - n)

variable {D Δ : ℝ} {d n : ℕ}

lemma dimensionalMasterIntegral_eq (D : ℝ) (n : ℕ) (Δ : ℝ) :
    dimensionalMasterIntegral D n Δ =
      Gamma (n - D / 2) / ((4 * π) ^ (D / 2) * Gamma n) * Δ ^ (D / 2 - n) := rfl

/-- For positive squared mass and positive propagator power, the scalar master integral
is positive when the dimension is less than twice the propagator power. -/
lemma dimensionalMasterIntegral_pos (hn : 0 < n) (hD : D < 2 * n) (hΔ : 0 < Δ) :
    0 < dimensionalMasterIntegral D n Δ := by
  have hg := Gamma_pos_of_pos (show 0 < (n : ℝ) - D / 2 by linarith)
  have hn' := Gamma_pos_of_pos (show 0 < (n : ℝ) by positivity)
  rw [dimensionalMasterIntegral_eq]
  positivity

/-!

## B. Agreement with momentum integration

-/

/-- In the convergence region the normalised momentum integral of a Euclidean scalar
propagator power equals the dimensionally regularised scalar master integral. -/
lemma integral_scalarPropagator_pow_eq_dimensionalMasterIntegral (hd : d < 2 * n)
    (hΔ : 0 < Δ) :
    (∫ ℓ : EuclideanSpace ℝ (Fin d), scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ n) / (2 * π) ^ d =
      dimensionalMasterIntegral d n Δ := by
  have hn : 0 < n := by omega
  have hg := Gamma_pos_of_pos (show 0 < (n : ℝ) by positivity)
  have hπ : (2 * π) ^ d = (4 * π) ^ ((d : ℝ) / 2) * π ^ ((d : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) pi_pos.le,
      show 4 * π * π = (2 * π) ^ 2 by ring, ← Real.rpow_natCast_mul (by positivity)]
    norm_num
    rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Real.rpow_natCast]
  rw [hπ, dimensionalMasterIntegral_eq,
    ← neg_sub (n : ℝ) (d / 2), Real.rpow_neg hΔ.le]
  have h := integral_scalarPropagator_pow_mul_Gamma hd hΔ
  rw [one_div, Real.inv_rpow hΔ.le] at h
  field_simp at h ⊢
  linear_combination h

/-!

## C. The pole near four dimensions

-/

/-- Near four dimensions the numerator gamma function in the dimensionally regularised
scalar master integral for a squared propagator has the regulator as its argument. -/
lemma dimensionalMasterIntegral_two (ε Δ : ℝ) :
    dimensionalMasterIntegral (4 - 2 * ε) 2 Δ =
      Gamma ε / (4 * π) ^ (2 - ε) * Δ ^ (-ε) := by
  rw [dimensionalMasterIntegral_eq, show (4 - 2 * ε) / 2 = 2 - ε by ring]
  norm_num [Gamma_add_one, Gamma_one]

/-- Multiplying the squared-propagator master integral by the regulator shifts
the gamma function away from its pole. -/
lemma mul_dimensionalMasterIntegral_two {ε : ℝ} (hε : ε ≠ 0) (Δ : ℝ) :
    ε * dimensionalMasterIntegral (4 - 2 * ε) 2 Δ =
      Gamma (ε + 1) / (4 * π) ^ (2 - ε) * Δ ^ (-ε) := by
  rw [dimensionalMasterIntegral_two, Gamma_add_one hε]
  ring

/-- The leading pole coefficient of the squared-propagator master integral near
four dimensions is independent of the positive squared mass. -/
lemma tendsto_mul_dimensionalMasterIntegral_two (hΔ : 0 < Δ) :
    Tendsto (fun ε => ε * dimensionalMasterIntegral (4 - 2 * ε) 2 Δ)
      (𝓝[≠] 0) (𝓝 (1 / (4 * π) ^ 2)) := by
  have hc : ContinuousAt (fun ε : ℝ => Gamma (ε + 1) / (4 * π) ^ (2 - ε) * Δ ^ (-ε)) 0 := by
    have hg : ContinuousAt (fun ε : ℝ => Gamma (ε + 1)) 0 :=
      (hasDerivAt_Gamma_of_pos (show (0 : ℝ) < 0 + 1 by norm_num)).continuousAt.comp
        (f := fun ε : ℝ => ε + 1)
        (by fun_prop : ContinuousAt (fun ε : ℝ => ε + 1) 0)
    exact (hg.div (by fun_prop) (by positivity)).mul (by fun_prop)
  refine Tendsto.congr' ?_ (show Tendsto (fun ε : ℝ =>
      Gamma (ε + 1) / (4 * π) ^ (2 - ε) * Δ ^ (-ε)) (𝓝[≠] 0) _ from ?_)
  · filter_upwards [self_mem_nhdsWithin] with ε hε using
      (mul_dimensionalMasterIntegral_two hε Δ).symm
  · simpa using hc.continuousWithinAt (s := {0}ᶜ) |>.tendsto

end FeynmanParametrisation
