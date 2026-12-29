/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-!

# Functions determined by their integrals against bounded continuous functions

## i. Overview

Consider a topological space where the indicator function of every closed set is a pointwise limit
of bounded continuous functions with values in `[0, 1]`. Pseudo-metrizable spaces are examples. On
such a space, an integrable function is determined up to null sets by its integrals against
nonnegative bounded continuous functions. By dominated convergence these integrals give the
integral of the function over every closed set. Mathlib's
`MeasureTheory.ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero` then concludes.

## ii. Key results

- `MeasureTheory.Integrable.ae_eq_zero_of_forall_integral_smul_eq_zero` : an integrable function
  whose integral against every nonnegative bounded continuous function vanishes is zero almost
  everywhere.

## iii. Table of contents

- A. Integrals against bounded continuous functions

## iv. References

* Wikipedia, Fundamental lemma of the calculus of variations, section Versions for discontinuous
  functions, the version for locally integrable functions.
  <https://en.wikipedia.org/wiki/Fundamental_lemma_of_the_calculus_of_variations#Versions_for_discontinuous_functions>.
  [ref: wikipedia_fundamental_lemma_calculus_of_variations]

-/

@[expose] public section

namespace MeasureTheory

open Filter Topology

/-!

## A. Integrals against bounded continuous functions

-/

variable {X E : Type*} [TopologicalSpace X] [HasOuterApproxClosed X] [MeasurableSpace X]
  [BorelSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {μ : Measure X}

/-- An integrable function whose integral against every nonnegative bounded continuous function
vanishes is zero almost everywhere. -/
lemma Integrable.ae_eq_zero_of_forall_integral_smul_eq_zero {f : X → E} (hf : Integrable f μ)
    (h : ∀ g : BoundedContinuousFunction X NNReal, ∫ x, (g x : ℝ) • f x ∂μ = 0) :
    f =ᵐ[μ] 0 := by
  refine ae_eq_zero_of_forall_setIntegral_isClosed_eq_zero hf fun s hs => ?_
  have hlim : Tendsto (fun n => ∫ x, (hs.apprSeq n x : ℝ) • f x ∂μ) atTop
      (𝓝 (∫ x, s.indicator f x ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
      (fun n => ((hs.apprSeq n).continuous.measurable.coe_nnreal_real.aestronglyMeasurable).smul
        hf.aestronglyMeasurable) hf.norm (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (by exact_mod_cast HasOuterApproxClosed.apprSeq_apply_le_one hs n x)
    · have hx := (continuous_apply x).continuousAt.tendsto.comp
        (HasOuterApproxClosed.tendsto_apprSeq hs)
      have hx' : Tendsto (fun n => (hs.apprSeq n x : ℝ)) atTop
          (𝓝 ((s.indicator (fun _ => (1 : NNReal)) x : NNReal) : ℝ)) :=
        (NNReal.continuous_coe.tendsto _).comp hx
      by_cases hxs : x ∈ s
      · simpa [Set.indicator_of_mem hxs] using hx'.smul_const (f x)
      · simpa [Set.indicator_of_notMem hxs] using hx'.smul_const (f x)
  rw [← integral_indicator hs.measurableSet]
  exact tendsto_nhds_unique hlim (by simpa only [h] using tendsto_const_nhds)

end MeasureTheory
