/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Termwise differentiation of convergent series

## i. Overview

A summable uniform bound on the derivatives allows termwise differentiation.
The conclusion retains convergence of the differentiated series so that the
result can be applied again to higher derivatives.

## ii. Key results

- `hasSum_deriv_of_bound` : convergence of the derivative series to the derivative of the sum.

## iii. Table of contents

- A. Differentiation under a summable bound

## iv. References

There are no references for this file.

-/

@[expose] public section

/-!
## A. Differentiation under a summable bound
-/

variable {ι 𝕜 F : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]
  {f : ι → 𝕜 → F} {s : 𝕜 → F} {u : ι → ℝ}

/-- Under a summable uniform bound on the derivatives, the derivative series
converges to the derivative of the sum. -/
lemma hasSum_deriv_of_bound (hs : ∀ x, HasSum (fun i => f i x) (s x))
    (hf : ∀ i, Differentiable 𝕜 (f i)) (hu : Summable u)
    (hb : ∀ i x, ‖deriv (f i) x‖ ≤ u i) (x : 𝕜) :
    HasSum (fun i => deriv (f i) x) (deriv s x) := by
  rw [← show (fun y => ∑' i, f i y) = s from funext fun y => (hs y).tsum_eq,
    deriv_tsum_apply hu hf hb (hs x).summable]
  exact (hu.of_norm_bounded fun i => hb i x).hasSum

/-- Summable uniform bounds through second order allow two differentiations
of a pointwise convergent series. -/
lemma hasSum_deriv_deriv_of_bound (hs : ∀ x, HasSum (fun i => f i x) (s x))
    (hf : ∀ i, Differentiable 𝕜 (f i)) (hf' : ∀ i, Differentiable 𝕜 (deriv (f i)))
    (hu : Summable u) (hb : ∀ i x, ‖deriv (f i) x‖ ≤ u i)
    {v : ι → ℝ} (hv : Summable v) (hc : ∀ i x, ‖deriv (deriv (f i)) x‖ ≤ v i) (x : 𝕜) :
    HasSum (fun i => deriv (deriv (f i)) x) (deriv (deriv s) x) :=
  hasSum_deriv_of_bound (f := fun i => deriv (f i))
    (hasSum_deriv_of_bound hs hf hu hb) hf' hv hc x
