/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
/-!

# The norm of a square-integrable function as an integral

## i. Overview

The square of the norm of an element of `L²` is the integral of the squared norm of any of its
representatives. This is the `L²` analogue of `MeasureTheory.L1.norm_eq_integral_norm`. Together
with dominated convergence, it turns convergence in `L²` into the convergence of a real
integral.

## ii. Key results

- `MeasureTheory.L2.norm_sq_eq_integral_norm_sq` : `‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ`.

## iii. Table of contents

- A. The squared norm

## iv. References

* Wikipedia, Lp space, section Lp spaces and Lebesgue integrals, the norm
  `(∫ |f| ^ p dμ) ^ (1 / p)`.
  <https://en.wikipedia.org/wiki/Lp_space#Lp_spaces_and_Lebesgue_integrals>.
  [ref: wikipedia_lp_space]

-/

@[expose] public section

namespace MeasureTheory.L2

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-!

## A. The squared norm

-/

/-- The square of the norm of an element of `L²` is the integral of the squared norm of its
values. -/
lemma norm_sq_eq_integral_norm_sq (f : Lp E 2 μ) : ‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ := by
  have h := (Lp.memLp f).eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
  have h0 : 0 ≤ ∫ a, ‖f a‖ ^ (2 : ℝ) ∂μ := integral_nonneg fun a => by positivity
  rw [Lp.norm_def, h, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofNat,
    ← Real.rpow_natCast, ← Real.rpow_mul h0]
  norm_num

end MeasureTheory.L2
