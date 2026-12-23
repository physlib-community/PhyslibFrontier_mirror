/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
/-!

# Derivatives of fields on spacetime

## i. Overview

The derivative `∂_ μ` of a finite superposition of differentiable fields, such as plane waves, is
the sum of their derivatives. Physlib's `SpaceTime.iteratedDeriv_sum` needs smooth terms.

## ii. Key results

- `SpaceTime.deriv_finset_sum` : the derivative of a finite sum of fields is the sum of their
  derivatives.

## iii. Table of contents

- A. Derivatives of finite sums

## iv. References

* None.

-/

@[expose] public section

namespace SpaceTime

/-!

## A. Derivatives of finite sums

-/

/-- The derivative along the coordinate `μ` of a finite sum of differentiable fields is the sum of
their derivatives. -/
lemma deriv_finset_sum {d : ℕ} {ι M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) (s : Finset ι) {f : ι → SpaceTime d → M}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    ∂_ μ (∑ i ∈ s, f i) = ∑ i ∈ s, ∂_ μ (f i) := by
  funext x
  rw [deriv_eq, fderiv_sum fun i hi => hf i hi x, Finset.sum_apply]
  simp only [sum_apply, deriv_eq]

end SpaceTime
