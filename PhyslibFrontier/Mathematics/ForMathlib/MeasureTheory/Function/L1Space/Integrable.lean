/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
/-!

# Integrability of a weighted function from that of its square weight

## i. Overview

Let `f` be an integrable function and `g` a real weight. If `g ^ 2 * ‖f‖` is integrable, then so
is `g * ‖f‖`. This is the inclusion of `L²` in `L¹` for the finite measure with density `‖f‖`.
The proof is the pointwise bound `|g| ≤ 1 + g ^ 2`. For example, a function whose second moment
is finite also has a finite first moment.

## ii. Key results

- `MeasureTheory.Integrable.mul_norm_of_integrable_sq_mul_norm` : if `f` and `g ^ 2 * ‖f‖` are
  integrable, so is `g * ‖f‖`.

## iii. Table of contents

- A. Weights and their squares

## iv. References

* Wikipedia, Lp space, section Embeddings, the inclusion of `Lq` in `Lp` for `p < q` on a finite
  measure space. <https://en.wikipedia.org/wiki/Lp_space#Embeddings>. [ref: wikipedia_lp_space]

-/

@[expose] public section

namespace MeasureTheory

variable {α E : Type*} {m : MeasurableSpace α} {μ : Measure α} [NormedAddCommGroup E]

/-!

## A. Weights and their squares

-/

/-- Let `f` be an integrable function and `g` an almost everywhere strongly measurable real
function. If `g ^ 2 * ‖f‖` is integrable, then so is `g * ‖f‖`. The proof uses the bound
`|g| ≤ 1 + g ^ 2`. -/
lemma Integrable.mul_norm_of_integrable_sq_mul_norm {f : α → E} {g : α → ℝ}
    (hf : Integrable f μ) (hg : AEStronglyMeasurable g μ)
    (hg₂ : Integrable (fun a => g a ^ 2 * ‖f a‖) μ) :
    Integrable (fun a => g a * ‖f a‖) μ :=
  (hf.norm.add hg₂).mono' (hg.mul hf.aestronglyMeasurable.norm) (ae_of_all _ fun a => by
    have := mul_nonneg (add_nonneg (sq_nonneg (|g a| - 1)) (abs_nonneg (g a))) (norm_nonneg (f a))
    rw [norm_mul, norm_norm, Real.norm_eq_abs, Pi.add_apply, ← sq_abs (g a)]
    nlinarith)

end MeasureTheory
