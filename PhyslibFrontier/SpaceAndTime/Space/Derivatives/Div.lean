/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Div
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Basic
/-!

# The divergence of a vector field of one coordinate

## i. Overview

A vector field that depends only on the coordinate `xᵢ`, such as a field that varies only with
the depth below a flat surface, has a simple divergence. Only the derivative along the `xᵢ` axis
appears, so `∇ ⬝ g(xᵢ) = gᵢ'(xᵢ)`. Only the component of the field along that axis contributes.
For example, Gauss's law for magnetism `∇ ⬝ B = 0` then says that the component of the magnetic
field `B` along the axis is the same everywhere.

## ii. Key results

- `Space.div_comp_eval` : the divergence of `x ↦ g (x i)`.

## iii. Table of contents

- A. The divergence of a vector field of one coordinate

## iv. References

* Wikipedia contributors, Divergence, section In arbitrary finite dimensions. The divergence in
  any number of dimensions is the sum of the derivatives of the components of the field, each
  along its own axis.
  <https://en.wikipedia.org/wiki/Divergence#In_arbitrary_finite_dimensions>.
  [ref: wikipedia_divergence]
* Wikipedia contributors, Gauss's law for magnetism, section Differential form. The law
  `∇ ⬝ B = 0` for the magnetic field `B`.
  <https://en.wikipedia.org/wiki/Gauss%27s_law_for_magnetism#Differential_form>.
  [ref: wikipedia_gauss_law_for_magnetism]

-/

@[expose] public section

namespace Space

/-!

## A. The divergence of a vector field of one coordinate

-/

/-- A vector field `x ↦ g (x i)` of the coordinate `xᵢ` alone has divergence `gᵢ'(xᵢ)`, the
derivative of its `i`-th component. -/
lemma div_comp_eval {d : ℕ} {g : ℝ → EuclideanSpace ℝ (Fin d)} (i : Fin d) (x : Space d)
    (hg : DifferentiableAt ℝ g (x i)) :
    (∇ ⬝ fun x => g (x i)) x = _root_.deriv (fun s => g s i) (x i) := by
  have hgj : ∀ j, DifferentiableAt ℝ (fun s => g s j) (x i) := differentiableAt_euclidean.mp hg
  simp [div, deriv_comp_eval (g := fun s => g s _) i _ x (hgj _)]

end Space
