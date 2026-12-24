/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L1Space.Integrable
/-!

# Integrability of weighted functions

## i. Overview

Let `f` be an integrable function and `g` a real weight. If `g ^ 2 * ‖f‖` is integrable, then so
is `g * ‖f‖`. This is the inclusion of `L²` in `L¹` for the finite measure with density `‖f‖`.
The proof is the pointwise bound `|g| ≤ 1 + g ^ 2`. For example, a function whose second moment
is finite also has a finite first moment.

For a function with values in a finite product, each component is bounded by the function in the
sup norm. So if `g * ‖f‖` is integrable for a nonnegative weight `g`, then so is `g` times the norm
of each component.

## ii. Key results

- `MeasureTheory.Integrable.mul_norm_of_integrable_sq_mul_norm` : if `f` and `g ^ 2 * ‖f‖` are
  integrable, so is `g * ‖f‖`.
- `MeasureTheory.Integrable.mul_norm_apply_of_mul_norm` : if `g * ‖f‖` is integrable, so is
  `g * ‖f · i‖` for each component `i`.

## iii. Table of contents

- A. Weights and their squares
- B. Components of a function with values in a product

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

/-!

## B. Components of a function with values in a product

-/

/-- Let `f` be an almost everywhere strongly measurable function with values in a finite product
of normed groups, and `g` a nonnegative almost everywhere strongly measurable real function. If
`g * ‖f‖` is integrable, then so is `g * ‖f · i‖` for each component `i`. The product carries the
sup norm, so each component is bounded by `‖f‖`. -/
lemma Integrable.mul_norm_apply_of_mul_norm {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, NormedAddCommGroup (F i)] {f : α → ∀ i, F i} {g : α → ℝ}
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (hg₀ : ∀ a, 0 ≤ g a)
    (h : Integrable (fun a => g a * ‖f a‖) μ) (i : ι) :
    Integrable (fun a => g a * ‖f a i‖) μ :=
  h.mono' (hg.mul ((continuous_apply i).comp_aestronglyMeasurable hf).norm)
    (ae_of_all _ fun a => by
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hg₀ a) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (hg₀ a))

end MeasureTheory
