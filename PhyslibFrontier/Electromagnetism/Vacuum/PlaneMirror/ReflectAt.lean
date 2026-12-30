/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ReflectDirection
/-!

# Images in a displaced plane mirror

## i. Overview

We locate a plane mirror by its signed distance from the origin along its unit normal.
Only the image of a point depends on this displacement. Differences of points and directions
still transform by the linear reflection through the origin.

## ii. Key results

- `reflectAt` : the image of a point in a displaced mirror.
- `reflectAt_eq_self_iff` : the fixed points are exactly the points on the mirror.
- `reflectAt_reflectAt` : two reflections in parallel mirrors give a translation.

## iii. Table of contents

- A. Images of points
- B. Directions and phases

## iv. References

* Wikipedia, Reflection (mathematics), section Reflection through a hyperplane in n dimensions.
  <https://en.wikipedia.org/wiki/Reflection_(mathematics)#Reflection_through_a_hyperplane_in_n_dimensions>.
  [ref: wikipedia_reflection_mathematics]

-/

@[expose] public section

open Space
open scoped InnerProductSpace

namespace Electromagnetism.PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-!

## A. Images of points

-/

/-- The image of a point in the mirror displaced by a signed distance `a` along its normal. -/
noncomputable def reflectAt (a : ℝ) (x : Space d) : Space d :=
  M.reflect x + (2 * a) • M.normal.unit

/-- Reflection moves a point along the normal by twice its distance to the mirror. -/
lemma reflectAt_apply (a : ℝ) (x : Space d) :
    M.reflectAt a x = x - (2 * (⟪x, M.normal.unit⟫_ℝ - a)) • M.normal.unit := by
  rw [reflectAt, reflect_apply]
  module

@[simp]
lemma reflectAt_zero (x : Space d) : M.reflectAt 0 x = M.reflect x := by
  simp [reflectAt]

/-- Reflection reverses the signed distance to the displaced mirror. -/
lemma inner_reflectAt_normal (a : ℝ) (x : Space d) :
    ⟪M.reflectAt a x, M.normal.unit⟫_ℝ = 2 * a - ⟪x, M.normal.unit⟫_ℝ := by
  rw [reflectAt, inner_add_left, inner_reflect_normal, real_inner_smul_left,
    real_inner_self_eq_norm_sq, M.normal.norm]
  ring

/-- A point coincides with its image exactly when it lies on the displaced mirror. -/
lemma reflectAt_eq_self_iff {a : ℝ} {x : Space d} :
    M.reflectAt a x = x ↔ ⟪x, M.normal.unit⟫_ℝ = a := by
  constructor
  · intro h
    have he := M.inner_reflectAt_normal a x
    rw [h] at he
    linarith
  · intro h
    simp [reflectAt_apply, h]

/-- Two reflections in parallel mirrors translate a point by twice the signed separation. -/
lemma reflectAt_reflectAt (a b : ℝ) (x : Space d) :
    M.reflectAt b (M.reflectAt a x) = x + (2 * (b - a)) • M.normal.unit := by
  rw [reflectAt_apply, inner_reflectAt_normal, reflectAt_apply]
  module

/-- Reflecting twice in one displaced mirror restores the original point. -/
@[simp]
lemma reflectAt_reflectAt_same (a : ℝ) (x : Space d) :
    M.reflectAt a (M.reflectAt a x) = x := by
  simp [reflectAt_reflectAt]

/-- Displacements between images transform independently of the mirror position. -/
lemma reflectAt_sub_reflectAt (a : ℝ) (x y : Space d) :
    M.reflectAt a x - M.reflectAt a y = M.reflect (x - y) := by
  rw [reflectAt, reflectAt, add_sub_add_right_eq_sub, map_sub]

/-- Reflection in a displaced mirror preserves distances. -/
lemma isometry_reflectAt (a : ℝ) : Isometry (M.reflectAt a) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, reflectAt_sub_reflectAt, LinearIsometryEquiv.norm_map, dist_eq_norm]

/-!

## B. Directions and phases

-/

/-- The image of a straight ray travels in the specular direction at any mirror displacement. -/
lemma reflectAt_add_smul (a : ℝ) (x : Space d) (r : ℝ) (s : Direction d) :
    M.reflectAt a (x + r • s.unit) = M.reflectAt a x + r • (M.reflectDirection s).unit := by
  rw [reflectAt, reflectAt, map_add, map_smul, reflectDirection_unit, add_right_comm]

/-- Displacing the mirror shifts the plane wave's spatial phase coordinate by twice the
projection of the displacement onto the incident direction. -/
lemma inner_reflectAt_unit (a : ℝ) (x : Space d) (s : Direction d) :
    ⟪M.reflectAt a x, s.unit⟫_ℝ =
      ⟪x, (M.reflectDirection s).unit⟫_ℝ + 2 * a * ⟪s.unit, M.normal.unit⟫_ℝ := by
  rw [reflectAt_apply, reflectDirection_unit, reflect_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm M.normal.unit s.unit]
  ring

end Electromagnetism.PlaneMirror
