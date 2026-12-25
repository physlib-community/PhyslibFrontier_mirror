/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Basic
/-!

# The curl of a vector field of one coordinate

## i. Overview

A vector field that depends only on the coordinate `x₀`, such as a field that varies only with
the depth below a flat surface, has a simple curl. Only derivatives along the `x₀` axis appear,
so `∇ × g(x₀) = (0, -g₂'(x₀), g₁'(x₀))`. In particular the curl has no component along the `x₀`
axis, and it involves only the components of the field perpendicular to that axis.

## ii. Key results

- `Space.curl_comp_eval_zero` : the curl of `x ↦ g (x 0)`.

## iii. Table of contents

- A. The curl of a vector field of one coordinate

## iv. References

* Wikipedia contributors, Curl (mathematics), section In Cartesian coordinate systems. The
  components of the curl in Cartesian coordinates. For a field of the coordinate `x₀` alone, only
  the derivatives along the `x₀` axis remain.
  <https://en.wikipedia.org/wiki/Curl_(mathematics)#In_Cartesian_coordinate_systems>.
  [ref: wikipedia_curl]

-/

@[expose] public section

namespace Space

/-!

## A. The curl of a vector field of one coordinate

-/

/-- A vector field `x ↦ g (x 0)` of the coordinate `x₀` alone has curl
`(0, -g₂'(x₀), g₁'(x₀))`, where `gᵢ` is the `i`-th component of `g`. -/
lemma curl_comp_eval_zero {g : ℝ → EuclideanSpace ℝ (Fin 3)} (x : Space)
    (hg : DifferentiableAt ℝ g (x 0)) :
    (∇ ⨯ fun x => g (x 0)) x = WithLp.toLp 2
      ![0, -_root_.deriv (fun s => g s 2) (x 0), _root_.deriv (fun s => g s 1) (x 0)] := by
  have hgi : ∀ i, DifferentiableAt ℝ (fun s => g s i) (x 0) := differentiableAt_euclidean.mp hg
  ext i
  fin_cases i <;>
    simp [curl, deriv_comp_eval (g := fun s => g s _) 0 _ x (hgi _)]

end Space
