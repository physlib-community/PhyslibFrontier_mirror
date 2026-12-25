/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-!

# Square-integrable functions: the norm as an integral, restrictions and bounded cut-offs

## i. Overview

The square of the norm of an element of `L²` is the integral of the squared norm of any of its
representatives. This is the `L²` analogue of `MeasureTheory.L1.norm_eq_integral_norm`. Together
with dominated convergence, it turns convergence in `L²` into the convergence of a real
integral.

As an example, restrict an element of `L²` to a sequence of measurable sets. Suppose almost every
point lies in all but finitely many of these sets. Then the restrictions tend to the function in
`L²`. Such restrictions are used to show that unbounded multiplication operators have a dense
domain.

Multiplying an element of `L²` by a real function need not give an element of `L²`. It does once
the product is set to zero where the absolute value of the function exceeds a bound. These
bounded cut-offs lie in the domain of the multiplication operator.

## ii. Key results

- `MeasureTheory.L2.norm_sq_eq_integral_norm_sq` : `‖f‖ ^ 2 = ∫ a, ‖f a‖ ^ 2 ∂μ`.
- `MeasureTheory.L2.tendsto_toLp_indicator` : restrictions to sets eventually containing almost
  every point tend to the function.
- `MeasureTheory.L2.memLp_indicator_abs_le_smul` : the product with a real function `φ`, cut off
  to `{a | |φ a| ≤ r}` for a real bound `r`, is in `L²`.

## iii. Table of contents

- A. The squared norm
- B. Restrictions to growing sets
- C. Bounded cut-offs of multiplication operators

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

/-!

## B. Restrictions to growing sets

-/

open Filter Topology in
/-- The restrictions of an element `f` of `L²` to measurable sets `S n` tend to `f` in `L²` when
almost every point lies in `S n` for all large `n`. -/
lemma tendsto_toLp_indicator {S : ℕ → Set α} (hS : ∀ n, MeasurableSet (S n))
    (hcover : ∀ᵐ a ∂μ, ∀ᶠ n in atTop, a ∈ S n) (f : Lp E 2 μ) :
    Tendsto (fun n => ((Lp.memLp f).indicator (hS n).nullMeasurableSet).toLp _) atTop
      (𝓝 f) := by
  have hmem : ∀ n, MemLp ((S n).indicator f) 2 μ := fun n =>
    (Lp.memLp f).indicator (hS n).nullMeasurableSet
  have h2 : Tendsto (fun n => ‖(hmem n).toLp _ - f‖ ^ 2) atTop (𝓝 0) := by
    simp only [norm_sq_eq_integral_norm_sq]
    have h := tendsto_integral_of_dominated_convergence (μ := μ) (f := fun _ => (0 : ℝ))
      (F := fun n a => ‖((hmem n).toLp _ - f) a‖ ^ 2) (fun a => ‖f a‖ ^ 2)
      (fun n => ((Lp.aestronglyMeasurable ((hmem n).toLp _ - f)).norm.pow 2))
      ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).1 (Lp.memLp f))
      (fun n => ?_) ?_
    · simpa using h
    · filter_upwards [Lp.coeFn_sub ((hmem n).toLp _) f, (hmem n).coeFn_toLp] with a h1 h2
      rw [h1, Pi.sub_apply, h2, Real.norm_of_nonneg (by positivity)]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      by_cases ha : a ∈ S n
      · rw [Set.indicator_of_mem ha, sub_self, norm_zero]
        exact norm_nonneg _
      · rw [Set.indicator_of_notMem ha, zero_sub, norm_neg]
    · filter_upwards [ae_all_iff.2 fun n => Lp.coeFn_sub ((hmem n).toLp _) f,
        ae_all_iff.2 fun n => (hmem n).coeFn_toLp, hcover] with a h1 h2 h3
      refine tendsto_const_nhds.congr' (h3.mono fun n ha => ?_)
      beta_reduce
      rw [h1 n, Pi.sub_apply, h2 n, Set.indicator_of_mem ha, sub_self, norm_zero,
        zero_pow two_ne_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := (Real.continuous_sqrt.tendsto 0).comp h2
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h
  exact h

/-!

## C. Bounded cut-offs of multiplication operators

-/

open Filter in
/-- An element `f` of `L²` multiplied by a real function `φ` is still square integrable once it
is cut off by a real bound `r`. The product is set to zero at the points `a` where `|φ a|`
exceeds `r`. -/
lemma memLp_indicator_abs_le_smul {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E] {φ : α → ℝ}
    (hφ : AEStronglyMeasurable φ μ) {r : ℝ} (hs : MeasurableSet {a | |φ a| ≤ r})
    (f : Lp E 2 μ) : MemLp ({a | |φ a| ≤ r}.indicator fun a => (φ a : 𝕜) • f a) 2 μ := by
  refine (Lp.memLp f).of_le_mul (c := |r|) (((RCLike.continuous_ofReal.comp_aestronglyMeasurable
    hφ).smul (Lp.aestronglyMeasurable f)).indicator hs) (Eventually.of_forall fun a => ?_)
  by_cases ha : |φ a| ≤ r
  · rw [Set.indicator_of_mem ha, norm_smul, RCLike.norm_ofReal]
    exact mul_le_mul_of_nonneg_right (ha.trans (le_abs_self r)) (norm_nonneg _)
  · rw [Set.indicator_of_notMem ha, norm_zero]
    positivity

end MeasureTheory.L2
