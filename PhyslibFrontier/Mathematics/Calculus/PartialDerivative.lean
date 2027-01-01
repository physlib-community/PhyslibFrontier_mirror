/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.Analysis.Calculus.FDeriv.Const
/-!

# Partial derivatives of functions of several coordinates

## i. Overview

A point of a chart is a function `ι → ℝ` from a finite set of coordinate labels to the real
numbers. The partial derivative `∂_a f` of a function `f` on the chart is its derivative along the
coordinate direction `a`. It is the Fréchet derivative of `f` applied to the unit vector in the
direction `a`.

The partial derivative of a function that depends on a single coordinate `i` is the ordinary
derivative in the direction `i`, and zero in every other direction.

## ii. Key results

- `partialDerivative` : the partial derivative of a function on the chart.
- `partialDerivative_of_hasDerivAt` : the partial derivatives of a function of one coordinate.
- `partialDerivative_of_eventuallyEq` : the same for a function that agrees with a function of
  one coordinate on a neighbourhood of the coordinate.

## iii. Table of contents

- A. The partial derivative
- B. Functions of a single coordinate

## iv. References

* None.

-/

@[expose] public section

/-!

## A. The partial derivative

-/

variable {ι : Type*} [DecidableEq ι]

/-- The partial derivative `∂_a f` of a function `f` on the chart `ι → ℝ` in the coordinate
direction `a`, at the point `p`. -/
noncomputable def partialDerivative (a : ι) (f : (ι → ℝ) → ℝ) (p : ι → ℝ) : ℝ :=
  fderiv ℝ f p (Pi.single a 1)

/-- The partial derivative of a constant function vanishes. -/
@[simp]
lemma partialDerivative_const (a : ι) (c : ℝ) (p : ι → ℝ) :
    partialDerivative a (fun _ => c) p = 0 := by
  simp [partialDerivative]

/-- The partial derivative of a function at a point depends only on its values near the point. -/
lemma partialDerivative_congr {f g : (ι → ℝ) → ℝ} {p : ι → ℝ}
    (h : f =ᶠ[nhds p] g) (a : ι) : partialDerivative a f p = partialDerivative a g p := by
  simp only [partialDerivative, h.fderiv_eq]

/-!

## B. Functions of a single coordinate

-/

variable [Fintype ι]

/-- The partial derivative of a function `f` of the coordinate `i` alone is its derivative `f'` in
the direction `i` and zero in every other direction. -/
lemma partialDerivative_of_hasDerivAt {f : ℝ → ℝ} {f' : ℝ} {i : ι}
    {p : ι → ℝ} (hf : HasDerivAt f f' (p i)) (a : ι) :
    partialDerivative a (fun q => f (q i)) p = if a = i then f' else 0 := by
  have h := (hf.comp_hasFDerivAt p (hasFDerivAt_apply (𝕜 := ℝ) i p)).fderiv
  simp only [partialDerivative]
  rw [show (fun q : ι → ℝ => f (q i)) = f ∘ fun q => q i from rfl, h]
  by_cases ha : a = i
  · simp [ha]
  · simp [ha, Ne.symm ha]

/-- The partial derivative of a function that equals a function `g` of the coordinate `i` alone
near the point is the derivative `g'` of `g` in the direction `i` and zero in every other
direction. -/
lemma partialDerivative_of_eventuallyEq {f : (ι → ℝ) → ℝ} {g : ℝ → ℝ} {g' : ℝ} {i : ι}
    {p : ι → ℝ} {s : Set ℝ} (hs : s ∈ nhds (p i)) (hf : ∀ q : ι → ℝ, q i ∈ s → f q = g (q i))
    (hg : HasDerivAt g g' (p i)) (a : ι) :
    partialDerivative a f p = if a = i then g' else 0 := by
  rw [← partialDerivative_of_hasDerivAt hg a]
  refine partialDerivative_congr ?_ a
  have : ∀ᶠ q : ι → ℝ in nhds p, q i ∈ s := (continuous_apply i).continuousAt.eventually hs
  filter_upwards [this] with q hq using hf q hq
