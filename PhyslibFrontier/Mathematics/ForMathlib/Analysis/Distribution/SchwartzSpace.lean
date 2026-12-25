/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
/-!

# The `L²` inner product with a Schwartz function

## i. Overview

A Schwartz function is square-integrable, so it defines an element of `L²`. Its inner product with
any other element of `L²` is the integral of the pointwise inner products. Mathlib's
`SchwartzMap.inner_toL2_toL2_eq` states this for two Schwartz functions with complex values. Here
only one of the two is a Schwartz function, and the values can be real or complex.

## ii. Key results

- `SchwartzMap.inner_toL2_eq_integral_inner` : the inner product of a Schwartz function with an
  element of `L²` is an integral.

## iii. Table of contents

- A. The inner product with an element of `L²`

## iv. References

* Wikipedia, Lp space, section Special cases (the inner product of `L²` as an integral).
  <https://en.wikipedia.org/wiki/Lp_space#Special_cases>. [ref: wikipedia_lp_space]

-/

@[expose] public section

namespace SchwartzMap

open MeasureTheory
open scoped SchwartzMap

/-!

## A. The inner product with an element of `L²`

-/

/-- The inner product in `L²` of a Schwartz function `f` and a square-integrable function `g` is the
integral of the inner products of their values. -/
lemma inner_toL2_eq_integral_inner {𝕜 E F : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [InnerProductSpace 𝕜 F]
    {μ : Measure E} [μ.HasTemperateGrowth] (f : 𝓢(E, F)) (g : Lp F 2 μ) :
    inner 𝕜 (f.toLp 2 μ) g = ∫ x, inner 𝕜 (f x) (g x) ∂μ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [f.coeFn_toLp two_ne_zero μ] with x hx
  rw [hx]

end SchwartzMap
