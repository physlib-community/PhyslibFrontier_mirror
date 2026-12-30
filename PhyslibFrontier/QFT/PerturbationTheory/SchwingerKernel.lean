/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
/-!

# Schwinger parametrisation of a scalar loop

## i. Overview

A positive Euclidean denominator can be exponentiated by introducing a proper time.
The resulting Gaussian in the loop momentum can be integrated before the proper time
when the dimension is less than twice the propagator power.

## ii. Key results

- `integral_schwingerKernel` recovers the propagator power up to a gamma factor.
- `integrable_schwingerKernel` justifies exchanging the two integrations.

## iii. Table of contents

- A. Proper time representation
- B. Momentum integration and convergence

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.2, equation (2.152).
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open Real MeasureTheory Set

namespace FeynmanParametrisation

/-!

## A. Proper time representation

-/

/-- The unnormalised Schwinger kernel for a scalar line of power `n` with
squared mass parameter `Δ`, proper time `t` and Euclidean loop momentum `ℓ`. -/
def schwingerKernel {d : ℕ} (n : ℕ) (Δ t : ℝ) (ℓ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  t ^ ((n : ℝ) - 1) * exp (-((‖ℓ‖ ^ 2 + Δ) * t))

variable {d n : ℕ} {Δ t : ℝ}

lemma schwingerKernel_eq (n : ℕ) (Δ t : ℝ) (ℓ : EuclideanSpace ℝ (Fin d)) :
    schwingerKernel n Δ t ℓ = t ^ ((n : ℝ) - 1) * exp (-((‖ℓ‖ ^ 2 + Δ) * t)) := rfl

lemma schwingerKernel_nonneg (n : ℕ) (Δ : ℝ) (ht : 0 < t)
    (ℓ : EuclideanSpace ℝ (Fin d)) : 0 ≤ schwingerKernel n Δ t ℓ := by
  rw [schwingerKernel_eq]
  positivity

/-- Integrating the Schwinger kernel over proper time gives the scalar propagator
power multiplied by its gamma normalisation for positive squared mass. -/
lemma integral_schwingerKernel (hn : 0 < n) (hΔ : 0 < Δ)
    (ℓ : EuclideanSpace ℝ (Fin d)) :
    ∫ t in Ioi 0, schwingerKernel n Δ t ℓ =
      scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ n * Gamma n := by
  rw [scalarPropagator_eq_inv, ← one_div, ← Real.rpow_natCast]
  exact integral_rpow_mul_exp_neg_mul_Ioi (by positivity) (by positivity)

/-!

## B. Momentum integration and convergence

-/

/-- The momentum dependence of the Schwinger kernel is Gaussian. -/
lemma schwingerKernel_eq_mul_exp_neg_mul_sq_norm (n : ℕ) (Δ t : ℝ) (ℓ : EuclideanSpace ℝ (Fin d)) :
    schwingerKernel n Δ t ℓ = t ^ ((n : ℝ) - 1) * exp (-(Δ * t)) * exp (-t * ‖ℓ‖ ^ 2) := by
  rw [schwingerKernel_eq, mul_assoc, ← exp_add]
  ring_nf

/-- Integrating the Schwinger kernel over loop momentum lowers its proper time
exponent by half the dimension. -/
lemma integral_momentum_schwingerKernel (d n : ℕ) (Δ : ℝ) (ht : 0 < t) :
    ∫ ℓ : EuclideanSpace ℝ (Fin d), schwingerKernel n Δ t ℓ =
      π ^ ((d : ℝ) / 2) * (t ^ ((n : ℝ) - d / 2 - 1) * exp (-(Δ * t))) := by
  simp_rw [schwingerKernel_eq_mul_exp_neg_mul_sq_norm]
  rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm ht,
    finrank_euclideanSpace_fin, Real.div_rpow pi_pos.le ht.le,
    show (n : ℝ) - d / 2 - 1 = n - 1 - d / 2 by ring, Real.rpow_sub ht ((n : ℝ) - 1) (d / 2)]
  ring

/-- The gamma function argument after integrating over loop momentum in dimension
`d` for a scalar propagator of power `n`. -/
def schwingerGammaArgument (d n : ℕ) : ℝ := (n : ℝ) - d / 2

lemma schwingerGammaArgument_eq (d n : ℕ) :
    schwingerGammaArgument d n = (n : ℝ) - d / 2 := rfl

lemma schwingerGammaArgument_pos (hd : d < 2 * n) : 0 < schwingerGammaArgument d n := by
  rw [schwingerGammaArgument_eq]
  have : (d : ℝ) < 2 * n := by exact_mod_cast hd
  linarith

/-- Integrating the Schwinger kernel over momentum and proper time gives the gamma
factor that controls ultraviolet convergence of the scalar loop. -/
lemma integral_integral_momentum_schwingerKernel (hd : d < 2 * n) (hΔ : 0 < Δ) :
    ∫ t in Ioi 0, ∫ ℓ : EuclideanSpace ℝ (Fin d), schwingerKernel n Δ t ℓ =
      π ^ ((d : ℝ) / 2) * ((1 / Δ) ^ ((n : ℝ) - d / 2) * Gamma (n - d / 2)) := by
  have h := schwingerGammaArgument_pos hd
  rw [schwingerGammaArgument_eq] at h
  rw [← integral_rpow_mul_exp_neg_mul_Ioi h hΔ, ← integral_const_mul]
  exact setIntegral_congr_fun measurableSet_Ioi fun _ ht =>
    integral_momentum_schwingerKernel d n Δ ht

/-- For positive squared mass, the Schwinger kernel is absolutely integrable over positive
proper times and all loop momenta when the dimension is less than twice the propagator power. -/
lemma integrable_schwingerKernel (hd : d < 2 * n) (hΔ : 0 < Δ) :
    Integrable (Function.uncurry (schwingerKernel (d := d) n Δ))
      ((volume.restrict (Ioi 0)).prod volume) := by
  have hm : Measurable (Function.uncurry (schwingerKernel (d := d) n Δ)) := by
    rw [show Function.uncurry (schwingerKernel (d := d) n Δ) =
        fun p => schwingerKernel n Δ p.1 p.2 from funext fun p =>
          Function.uncurry_apply_pair _ p.1 p.2]
    simp_rw [schwingerKernel_eq]
    fun_prop
  apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht' : 0 < t := ht
    by_contra h
    have he := integral_momentum_schwingerKernel d n Δ ht'
    have hz := integral_undef h
    simp only [Function.uncurry_apply_pair] at hz
    rw [hz] at he
    exact (ne_of_gt (by positivity)) he.symm
  · by_contra h
    have he := integral_integral_momentum_schwingerKernel hd hΔ
    have hz := integral_undef h
    have heq : (∫ t in Ioi 0, ∫ ℓ : EuclideanSpace ℝ (Fin d),
        ‖schwingerKernel n Δ t ℓ‖) = 0 := hz
    have hp := schwingerGammaArgument_pos hd
    have hg := Gamma_pos_of_pos hp
    rw [schwingerGammaArgument_eq] at hg
    apply (ne_of_gt (by positivity : 0 < π ^ ((d : ℝ) / 2) *
      ((1 / Δ) ^ ((n : ℝ) - d / 2) * Gamma (n - d / 2))))
    rw [← he]
    refine Eq.trans ?_ heq
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    simp only [Real.norm_eq_abs, abs_of_nonneg (schwingerKernel_nonneg n Δ ht _)]

end FeynmanParametrisation
