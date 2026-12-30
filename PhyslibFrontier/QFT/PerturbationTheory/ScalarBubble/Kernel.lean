/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.DimensionalMasterIntegral
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarBubble.EffectiveMassSquared
/-!

# Feynman parameter kernel of the massive scalar bubble

## i. Overview

The two scalar propagators combine into a squared propagator under a parameter
integral. Below four dimensions the momentum integral of this positive kernel
is continuous on the closed parameter interval.

## ii. Key results

- `integral_kernel` evaluates the momentum integral at fixed Feynman parameter.
- `integrable_kernel` justifies interchanging parameter and momentum integration.

## iii. Table of contents

- A. Squared propagator
- B. Absolute convergence and momentum integration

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

## A. Squared propagator

-/

/-- Squared propagator in the parameter representation of the bubble at external
momentum `p`, parameter `x` and loop momentum `ℓ`. -/
def kernel (p : EuclideanSpace ℝ (Fin d)) (x : ℝ) (ℓ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  scalarPropagator (‖ℓ + x • p‖ ^ 2 + B.effectiveMassSquared (‖p‖ ^ 2) x) ^ 2

/-!

## B. Absolute convergence and momentum integration

-/

/-- Below four dimensions the momentum integral of the massive bubble kernel at fixed
Feynman parameter gives the unnormalised master integral for the effective mass. -/
lemma integral_kernel (p : EuclideanSpace ℝ (Fin d)) (hd : d < 4) (hx : x ∈ Icc (0 : ℝ) 1) :
    (∫ ℓ, B.kernel p x ℓ) =
      dimensionalMasterIntegral d 2 (B.effectiveMassSquared (‖p‖ ^ 2) x) * (2 * π) ^ d := by
  have h := integral_scalarPropagator_pow_eq_dimensionalMasterIntegral (n := 2) hd
    (B.effectiveMassSquared_pos (sq_nonneg ‖p‖) hx)
  exact (integral_add_right_eq_self (fun ℓ : EuclideanSpace ℝ (Fin d) =>
    scalarPropagator (‖ℓ‖ ^ 2 + B.effectiveMassSquared (‖p‖ ^ 2) x) ^ 2) (x • p)).trans
      ((div_eq_iff (by positivity)).mp h)

/-- Below four dimensions the massive bubble kernel is absolutely integrable in
loop momentum and Feynman parameter together. -/
lemma integrable_kernel (p : EuclideanSpace ℝ (Fin d)) (hd : d < 4) :
    Integrable (Function.uncurry (B.kernel p))
      ((volume.restrict (Ioc (0 : ℝ) 1)).prod volume) := by
  have hm : Measurable (Function.uncurry (B.kernel p)) := by
    simp only [Function.uncurry_def, kernel]
    simp_rw [scalarPropagator_eq_inv]
    have hc := (B.continuous_effectiveMassSquared (‖p‖ ^ 2)).measurable
    fun_prop
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (integrable_scalarPropagator_pow (n := 2) hd
      (B.effectiveMassSquared_pos (sq_nonneg ‖p‖) (Ioc_subset_Icc_self hx))).comp_add_right (x • p)
  · have hi := (B.continuousOn_dimensionalMasterIntegral d (sq_nonneg ‖p‖)).integrableOn_Icc
      (μ := volume)
    refine ((hi.mono_set Ioc_subset_Icc_self).mul_const ((2 * π) ^ d)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [← B.integral_kernel p hd (Ioc_subset_Icc_self hx)]
    exact integral_congr_ae (Eventually.of_forall fun ℓ =>
      (Real.norm_of_nonneg (show 0 ≤ B.kernel p x ℓ from sq_nonneg _)).symm)

end FeynmanParametrisation.ScalarBubble
