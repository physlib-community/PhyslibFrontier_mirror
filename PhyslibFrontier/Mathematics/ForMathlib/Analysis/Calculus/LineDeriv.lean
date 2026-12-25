/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.Calculus.MeanValue
/-!

# Continuous directional derivatives give a Fréchet derivative

## i. Overview

A function can have a derivative in every direction at a point without being differentiable there.
This cannot happen if the directional derivatives exist near the point, are linear in the
direction, and are continuous at the point. Then the function is Fréchet differentiable, and the
Fréchet derivative gives the directional derivatives.

The proof compares `f (x + v)` with `f x + f' x v` along the segment from `x` to `x + v`, using the
mean value inequality. It works in any real normed space.

## ii. Key results

- `hasFDerivAt_of_hasLineDerivAt` : directional derivatives that are linear in the direction and
  continuous at a point give the Fréchet derivative there.

## iii. Table of contents

- A. Fréchet derivative from directional derivatives

## iv. References

* Wikipedia contributors, Differentiable function, section Differentiability in higher dimensions
  (the statement for continuous partial derivatives in finite dimensions).
  <https://en.wikipedia.org/wiki/Differentiable_function#Differentiability_in_higher_dimensions>.
  [ref: wikipedia_differentiable_function]

-/

@[expose] public section

open Filter Topology

/-!

## A. Fréchet derivative from directional derivatives

-/

/-- If near `x` the function `f` has the derivative `f' z v` at `z` in every direction `v`, and the
continuous linear maps `f' z` are continuous in `z` at `x`, then `f' x` is the Fréchet derivative of
`f` at `x`. -/
lemma hasFDerivAt_of_hasLineDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E → E →L[ℝ] F} {x : E}
    (hf : ∀ᶠ z in 𝓝 x, ∀ v, HasLineDerivAt ℝ f (f' z v) z v) (hf' : ContinuousAt f' x) :
    HasFDerivAt f (f' x) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hf.and (hf'.eventually (Metric.closedBall_mem_nhds (f' x) hε)))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with v hv
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : x + t • v ∈ Metric.ball x δ := by
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg v) ht.2).trans_lt (mem_ball_zero_iff.1 hv)
  have hderiv (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun s : ℝ => f (x + s • v) - s • f' x v) (f' (x + t • v) v - f' x v) t := by
    have h := HasDerivAt.scomp_of_eq t ((hball _ (hmem t ht)).1 v)
      ((hasDerivAt_id t).sub_const t) (by simp)
    refine ((h.sub ((hasDerivAt_id t).smul_const (f' x v))).congr_deriv
      (by simp)).congr_of_eventuallyEq (.of_forall fun s => ?_)
    simp [add_assoc, ← add_smul]
  have hbound := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t ht => (hderiv t ht).hasDerivWithinAt) (C := ε * ‖v‖) fun t ht => by
      rw [← _root_.sub_apply]
      exact ((f' (x + t • v) - f' x).le_opNorm v).trans (mul_le_mul_of_nonneg_right
        (mem_closedBall_iff_norm.1 (hball _ (hmem t (Set.Ico_subset_Icc_self ht))).2)
        (norm_nonneg v))
  simpa [sub_right_comm] using hbound
