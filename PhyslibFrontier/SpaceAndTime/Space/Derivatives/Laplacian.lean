/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Laplacian
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Basic
/-!

# The Laplacian of a function of one coordinate

## i. Overview

A field that depends only on the coordinate `xᵢ`, such as a plane wave or a field that varies
only with the depth below a flat surface, has a simple Laplacian. It is the second derivative
along that coordinate, so `Δ g(xᵢ) = g''(xᵢ)`. This turns a three-dimensional equation such as the
London screening equation into an ordinary differential equation. The vector Laplacian `Δᵥ` acts
on each Cartesian component, so the same holds for vector fields.

The formula `Δ g(xᵢ) = g''(xᵢ)` holds for every function `g` of one coordinate, differentiable or
not. It uses Lean's convention that a derivative which does not exist has the value zero.

## ii. Key results

- `Space.laplacianVec_apply` : the components of the vector Laplacian `Δᵥ`.
- `Space.laplacian_comp_eval` : the Laplacian of `x ↦ g (x i)` is `g''(xᵢ)`.

## iii. Table of contents

- A. Components of the vector Laplacian
- B. The Laplacian of a function of one coordinate

## iv. References

* Wikipedia contributors, Laplace operator, section Definition. In Cartesian coordinates the
  Laplacian is the sum of the second derivatives along the coordinate axes.
  <https://en.wikipedia.org/wiki/Laplace_operator#Definition>. [ref: wikipedia_laplace_operator]
* Wikipedia contributors, Laplace operator, section Vector Laplacian. In Cartesian coordinates
  the vector Laplacian of a vector field is the Laplacian of each of its components.
  <https://en.wikipedia.org/wiki/Laplace_operator#Vector_Laplacian>.
  [ref: wikipedia_laplace_operator]
* Wikipedia contributors, London equations, section London penetration depth. The London
  screening equation `Δᵥ B = (1 / λ²) B` for the magnetic field `B` in a superconductor with
  penetration depth `λ`. For a field that depends only on the depth below a flat surface, its
  solution decays exponentially with the depth.
  <https://en.wikipedia.org/wiki/London_equations#London_penetration_depth>.
  [ref: wikipedia_london_equations]

-/

@[expose] public section

namespace Space

/-!

## A. Components of the vector Laplacian

-/

/-- The `i`-th component of the vector Laplacian of a vector field is the Laplacian of its
`i`-th component. -/
lemma laplacianVec_apply {d : ℕ} (f : Space d → EuclideanSpace ℝ (Fin d)) (x : Space d)
    (i : Fin d) : Δᵥ f x i = Δ (fun y => f y i) x := rfl

/-!

## B. The Laplacian of a function of one coordinate

-/

/-- The Laplacian of a function `x ↦ g (x i)` of the coordinate `xᵢ` alone is the second
derivative `g''(xᵢ)`. -/
lemma laplacian_comp_eval {d : ℕ} (g : ℝ → ℝ) (i : Fin d) (x : Space d) :
    Δ (fun x => g (x i)) x = _root_.deriv (_root_.deriv g) (x i) := by
  have h (j : Fin d) : ∂[j] (fun x => g (x i)) =
      fun x => if j = i then _root_.deriv g (x i) else 0 :=
    funext (deriv_comp_eval g i j)
  rw [laplacian_eq_sum_snd_deriv]
  simp only [h]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj, deriv_const]) (by simp)]
  simpa using deriv_comp_eval (_root_.deriv g) i i x

end Space
