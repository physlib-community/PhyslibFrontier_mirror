/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedCurve.Minkowski
public import PhyslibFrontier.Relativity.General.LorentzianMetric.TimeOrientation.FutureDirectedTimelikeCurve.Basic
/-!

# Future-directed timelike curves in flat spacetime

## i. Overview

In flat spacetime an observer with constant velocity moves on a straight line. The observer follows
a future-directed timelike curve when the velocity points strictly inside the future light cone.

Along any future-directed timelike curve the time which has passed is more than the distance
covered. So the curve ends strictly inside the future light cone of its start.

## ii. Key results

- `LorentzianMetric.TimeOrientation.minkowski_isFutureDirectedTimelikeCurveOn_add_smul` : uniform
  motion slower than light, towards the future, is a future-directed timelike curve.
- `LorentzianMetric.TimeOrientation.IsFutureDirectedTimelikeCurveOn.`
  `minkowski_mem_interiorFutureLightCone` : a future-directed timelike curve ends strictly inside
  the future light cone of its start.

## iii. Table of contents

- A. Observers at constant velocity
- B. Observers stay inside the light cone

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.2 (timelike curves),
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

## A. Observers at constant velocity

-/

/-- An observer with constant velocity inside the future light cone follows a future-directed
timelike curve in flat spacetime. -/
lemma minkowski_isFutureDirectedTimelikeCurveOn_add_smul (p : SpaceTime d) {v : SpaceTime d}
    (hv : v ∈ interiorFutureLightCone 0) (hs : UniqueDiffOn ℝ s) :
    (minkowski d n).IsFutureDirectedTimelikeCurveOn (fun t ↦ p + t • v) s := by
  have hvel (t : ℝ) :=
    (minkowski_isTimelike_and_isFutureDirected_iff (n := n) (x := p + t • v)).mpr hv
  have hv0 : v ≠ 0 := (hvel 0).1.ne_zero
  have hc := causallyFollows_iff.mpr (Or.inl hv)
  refine ⟨minkowski_isFutureDirectedCurveOn_add_smul p hv0 hc hs, fun t ht ↦ ?_⟩
  rw [velocityWithin_add_smul p v (hs t ht)]
  exact (hvel t).1

/-!

## B. Observers stay inside the light cone

-/

/-- The end of a future-directed timelike curve in flat spacetime is strictly inside the future
light cone of its start. -/
lemma IsFutureDirectedTimelikeCurveOn.minkowski_mem_interiorFutureLightCone
    (h : (minkowski d n).IsFutureDirectedTimelikeCurveOn γ (Icc a b)) (hab : a < b) :
    γ b ∈ interiorFutureLightCone (γ a) := by
  obtain ⟨u, hu, huw⟩ := exists_dual_vector'' ℝ ((γ b).spatialPart - (γ a).spatialPart)
  have hf (t : ℝ) (ht : t ∈ Icc a b) :=
    hasDerivWithinAt_timeComponent_sub_apply_spatialPart
      (h.toIsFutureDirectedCurveOn.minkowski_hasDerivWithinAt ht) u
  have hmono : StrictMonoOn (fun r ↦ (γ r).timeComponent - u (γ r).spatialPart)
      (Icc a b) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc a b)
      (fun t ht ↦ (hf t ht).continuousWithinAt)
      (fun t ht ↦ (hf t (interior_subset ht)).mono interior_subset) fun t ht ↦ ?_
    have ht' := interior_subset ht
    have hv : derivWithin γ (Icc a b) t ∈ interiorFutureLightCone 0 := by
      rw [← velocityWithin_eq_derivWithin (𝕜 := ℝ)]
      exact minkowski_isTimelike_and_isFutureDirected_iff.mp
        ⟨h.isTimelike t ht', h.isFutureDirected t ht'⟩
    rw [mem_interiorFutureLightCone_zero_iff] at hv
    exact sub_pos.mpr ((Real.le_norm_self _).trans_lt
      ((u.le_of_opNorm_le hu _).trans_lt (by rwa [one_mul])))
  have := hmono (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hab
  rw [map_sub] at huw
  rw [mem_interiorFutureLightCone_iff_norm_spatialPart_lt, ← show _ = ‖_‖ from huw]
  linarith

end TimeOrientation

end LorentzianMetric

end GeneralRelativity
