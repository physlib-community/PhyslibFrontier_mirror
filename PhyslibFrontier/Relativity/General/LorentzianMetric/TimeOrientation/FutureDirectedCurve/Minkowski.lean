/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import PhyslibFrontier.Relativity.Causality.CausallyFollows
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedCurve.Basic
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.Minkowski
/-!

# Future-directed curves in flat spacetime

## i. Overview

In flat spacetime a particle or light ray with constant velocity moves on a straight line. It
follows a future-directed curve when its velocity points into the causal future.

Along any future-directed curve the time which has passed is at least the distance covered. So the
curve ends inside or on the future light cone of its start.

## ii. Key results

- `LorentzianMetric.TimeOrientation.minkowski_isFutureDirectedCurveOn_add_smul` : uniform motion
  with a future-directed velocity is a future-directed curve.
- `LorentzianMetric.TimeOrientation.IsFutureDirectedCurveOn.minkowski_causallyFollows` : the end
  of a future-directed curve causally follows its start.

## iii. Table of contents

- A. Straight signals
- B. Signals stay inside the light cone

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (causal curves),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS2>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 14, the section on
  causality relations. [ref: oneill1983semi]

-/

@[expose] public section

open Set Manifold Lorentz Lorentz.Vector

open scoped Manifold ContDiff

namespace GeneralRelativity

namespace LorentzianMetric

namespace TimeOrientation

variable {d : ℕ} {n : WithTop ℕ∞} {γ : ℝ → SpaceTime d} {s : Set ℝ} {a b : ℝ}

/-!

## A. Straight signals

-/

/-- A particle or light ray with constant future-directed velocity follows a future-directed curve
in flat spacetime. -/
lemma minkowski_isFutureDirectedCurveOn_add_smul (p : SpaceTime d) {v : SpaceTime d}
    (hv0 : v ≠ 0) (hv : causallyFollows 0 v) (hs : UniqueDiffOn ℝ s) :
    (minkowski d n).IsFutureDirectedCurveOn (fun t ↦ p + t • v) s where
  contMDiffOn :=
    (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn
  isFutureDirected t ht := by
    rw [velocityWithin_add_smul p v (hs t ht)]
    exact (minkowski_isFutureDirected_iff_ne_zero_and_causallyFollows (x := p + t • v)).mpr
      ⟨hv0, hv⟩

/-!

## B. Signals stay inside the light cone

-/

/-- A future-directed curve in flat spacetime has a velocity at each of its parameters. -/
lemma IsFutureDirectedCurveOn.minkowski_hasDerivWithinAt
    (h : (minkowski d n).IsFutureDirectedCurveOn γ s) {t : ℝ} (ht : t ∈ s) :
    HasDerivWithinAt γ (derivWithin γ s t) s t :=
  (mdifferentiableWithinAt_iff_differentiableWithinAt.mp
    (h.mdifferentiableWithinAt ht)).hasDerivWithinAt

/-- The end of a future-directed curve in flat spacetime is inside or on the future light cone of
its start. -/
lemma IsFutureDirectedCurveOn.minkowski_causallyFollows
    (h : (minkowski d n).IsFutureDirectedCurveOn γ (Icc a b)) (hab : a ≤ b) :
    causallyFollows (γ a) (γ b) := by
  obtain ⟨u, hu, huw⟩ := exists_dual_vector'' ℝ ((γ b).spatialPart - (γ a).spatialPart)
  have hf (t : ℝ) (ht : t ∈ Icc a b) :=
    hasDerivWithinAt_timeComponent_sub_apply_spatialPart (h.minkowski_hasDerivWithinAt ht) u
  have hmono : MonotoneOn (fun r ↦ (γ r).timeComponent - u (γ r).spatialPart)
      (Icc a b) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun t ht ↦ (hf t ht).continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have hv := h.isFutureDirected t (interior_subset ht)
    rw [velocityWithin_eq_derivWithin] at hv
    have hc := norm_spatialPart_le_timeComponent_of_causallyFollows
      (minkowski_isFutureDirected_iff_ne_zero_and_causallyFollows.mp hv).2
    exact sub_nonneg.mpr ((Real.le_norm_self _).trans
      ((u.le_of_opNorm_le hu _).trans (by rwa [one_mul])))
  have := hmono (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  rw [map_sub] at huw
  rw [causallyFollows_iff_norm_spatialPart_le, ← show _ = ‖_‖ from huw]
  linarith

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
