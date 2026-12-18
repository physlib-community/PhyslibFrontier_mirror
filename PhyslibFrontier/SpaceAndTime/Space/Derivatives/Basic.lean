/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Derivatives.Basic
/-!

# Derivatives of a function of one coordinate

## i. Overview

Many fields in physics depend on only one Cartesian coordinate. Examples are a plane wave, or a
field that varies only with the depth below a flat surface. In this module we compute the partial
derivatives `∂[j]` of such a function `x ↦ g (x i)`. Only the derivative along the `i`-th axis is
nonzero, and it is the ordinary derivative of `g`.

## ii. Key results

- `Space.deriv_comp_eval` : the partial derivatives of a function of one coordinate.

## iii. Table of contents

- A. Partial derivatives of a function of one coordinate

## iv. References

* None.

-/

@[expose] public section

namespace Space

/-!

## A. Partial derivatives of a function of one coordinate

-/

/-- A function `x ↦ g (x i)` of the `i`-th coordinate alone has partial derivative `g'(x i)`
along the `i`-th axis, and zero along every other axis. -/
lemma deriv_comp_eval {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M] {g : ℝ → M}
    (i j : Fin d) (x : Space d) (hg : DifferentiableAt ℝ g (x i)) :
    ∂[j] (fun x => g (x i)) x = if j = i then _root_.deriv g (x i) else 0 := by
  have h := hg.hasFDerivAt.comp x (eval_differentiable i x).hasFDerivAt
  rw [deriv_eq, show (fun x : Space d => g (x i)) = g ∘ fun x => x i from rfl, h.fderiv,
    ContinuousLinearMap.comp_apply, ← deriv_eq, deriv_component]
  split_ifs <;> simp

end Space
