/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Basic
/-!

# Partial derivatives of fields on space

## i. Overview

The rate of change of a vector field `f` along a vector `y` has components
`fderiv ℝ f x y j = ∑ i, y i * ∂[i] (f · j) x`. This expresses the derivative of the field along
any direction through the partial derivatives `∂[i]` along the coordinate axes.

Many fields in physics depend on only one Cartesian coordinate. Examples are a plane wave, or a
field that varies only with the depth below a flat surface. We also compute the partial
derivatives of such a function `x ↦ g (x i)`. Only the derivative along the `i`-th axis is
nonzero, and it is the ordinary derivative of `g`.

The function `x ↦ g (x i)` is differentiable at a point `x` exactly when `g` is differentiable at
`x i`. So the formula for its partial derivatives holds for every `g`, differentiable or not. It
uses Lean's convention that a derivative which does not exist has the value zero.

## ii. Key results

- `Space.fderiv_apply_eq_sum_deriv` : the components of the derivative of a vector field along a
  vector, `fderiv ℝ f x y j = ∑ i, y i * ∂[i] (f · j) x`.
- `Space.differentiableAt_comp_eval_iff` : a function `x ↦ g (x i)` of one coordinate is
  differentiable at `x` exactly when `g` is differentiable at `x i`.
- `Space.deriv_comp_eval` : the partial derivatives of a function of one coordinate.

## iii. Table of contents

- A. Derivatives of a vector field along a vector
- B. Partial derivatives of a function of one coordinate

## iv. References

* Wikipedia contributors, Del, section Directional derivative. The derivative of a field along
  a vector is the sum of its partial derivatives along the coordinate axes, weighted by the
  components of the vector. On a vector field it acts on each component.
  <https://en.wikipedia.org/wiki/Del#Directional_derivative>. [ref: wikipedia_del]

-/

@[expose] public section

namespace Space

/-!

## A. Derivatives of a vector field along a vector

-/

/-- At a point `x` where the vector field `f` is differentiable, the `j`-th component of its
derivative along a vector `y` is `fderiv ℝ f x y j = ∑ i, y i * ∂[i] (f · j) x`. -/
lemma fderiv_apply_eq_sum_deriv {d n : ℕ} {f : Space d → EuclideanSpace ℝ (Fin n)} {x : Space d}
    (hf : DifferentiableAt ℝ f x) (y : Space d) (j : Fin n) :
    fderiv ℝ f x y j = ∑ i, y i * ∂[i] (f · j) x := by
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp x hf.hasFDerivAt).fderiv
  exact (DFunLike.congr_fun h y).symm.trans (fderiv_eq_sum_deriv _ x y)

/-!

## B. Partial derivatives of a function of one coordinate

-/

variable {d : ℕ} {M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- A function `x ↦ g (x i)` of the `i`-th coordinate alone is differentiable at the point `x`
exactly when `g` is differentiable at `x i`. -/
lemma differentiableAt_comp_eval_iff {g : ℝ → M} {i : Fin d} {x : Space d} :
    DifferentiableAt ℝ (fun x : Space d => g (x i)) x ↔ DifferentiableAt ℝ g (x i) := by
  refine ⟨fun h => ?_, fun h => h.comp x (eval_differentiable i x)⟩
  have hline : DifferentiableAt ℝ (fun s : ℝ => x + (s - x i) • basis i) (x i) := by fun_prop
  have h' : DifferentiableAt ℝ (fun x : Space d => g (x i)) (x + (x i - x i) • basis i) := by
    simpa using h
  simpa [Function.comp_def] using h'.comp (x i) hline

/-- A function `x ↦ g (x i)` of the `i`-th coordinate alone has partial derivative
`deriv g (x i)` along the `i`-th axis, and zero along every other axis. -/
lemma deriv_comp_eval (g : ℝ → M) (i j : Fin d) (x : Space d) :
    ∂[j] (fun x => g (x i)) x = if j = i then _root_.deriv g (x i) else 0 := by
  by_cases hg : DifferentiableAt ℝ g (x i)
  · have h := hg.hasFDerivAt.comp x (eval_differentiable i x).hasFDerivAt
    rw [deriv_eq, show (fun x : Space d => g (x i)) = g ∘ fun x => x i from rfl, h.fderiv,
      ContinuousLinearMap.comp_apply, ← deriv_eq, deriv_component]
    split_ifs <;> simp
  · rw [deriv_eq, fderiv_zero_of_not_differentiableAt (differentiableAt_comp_eval_iff.not.mpr hg),
      deriv_zero_of_not_differentiableAt hg]
    simp

end Space
