/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Potential
/-!

# Static energy density in φ⁴ theory

## i. Overview

The static energy per unit length is the sum of the gradient energy density
and the double-well potential at the local field value.

## ii. Key results

- `ScalarField.PhiFour.energyDensity_nonneg` gives pointwise nonnegativity.
- `ScalarField.PhiFour.continuous_energyDensity` gives continuity for C¹ profiles.

## iii. Table of contents

- A. Static energy density

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [section 2](https://arxiv.org/pdf/2009.00355#page=4), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

variable (P : PhiFour) {φ : ℝ → ℝ}

/-!

## A. Static energy density

-/

/-- The static energy density of a field profile, including gradient and potential energy. -/
def energyDensity (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv φ x ^ 2 / 2 + P.potential (φ x)

/-- The static energy density is nonnegative. -/
lemma energyDensity_nonneg (φ : ℝ → ℝ) (x : ℝ) : 0 ≤ P.energyDensity φ x :=
  add_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) (P.potential_nonneg _)

lemma continuous_energyDensity (hφ : ContDiff ℝ 1 φ) : Continuous (P.energyDensity φ) :=
  ((hφ.continuous_deriv le_rfl).pow 2 |>.div_const 2).add
    (P.continuous_potential.comp hφ.continuous)

end ScalarField.PhiFour
