/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Module
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-!

# Plane mirrors

## i. Overview

A plane mirror is a flat, perfectly conducting surface. We take it to be the plane through the
origin perpendicular to a unit normal.

In this module we define the mirror, its plane and the mirror image of a point of space. The
mirror image of a point has its component along the normal reversed and its components along the
mirror kept. Physlib's electric field takes its values in `EuclideanSpace ℝ (Fin d)`, so we also
define the mirror image of such a field vector.

The other modules of this folder build on these mirror images. They give the reflection in the
mirror as a Lorentz transformation, the law of reflection, the wave reflected by the mirror and
the boundary condition at its surface.

## ii. Key results

- `PlaneMirror` : a flat mirror, given by its unit normal.
- `PlaneMirror.plane` : the plane of the mirror.
- `PlaneMirror.reflect` : the mirror image of a point of space.
- `PlaneMirror.reflect_apply` : the mirror image of a point is the point minus twice its part
  along the normal.
- `PlaneMirror.reflectField` : the mirror image of an electric field vector.

## iii. Table of contents

- A. The plane mirror
- B. Mirror images of points
- C. Mirror images of field vectors

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.1 (a perfect conductor and the
  fields at its surface). [ref: jackson1999classical]
* Wikipedia, Reflection (mathematics), section "Reflection through a hyperplane in n dimensions",
  the formula for the mirror image of a vector in the hyperplane through the origin with a given
  normal.
  <https://en.wikipedia.org/wiki/Reflection_(mathematics)#Reflection_through_a_hyperplane_in_n_dimensions>.
  [ref: wikipedia_reflection_mathematics]

-/

@[expose] public section

namespace Electromagnetism

open Space
open scoped InnerProductSpace

/-!

## A. The plane mirror

-/

/-- A flat, perfectly conducting mirror in `d`-dimensional space. It is the plane through the
origin perpendicular to its unit normal. -/
structure PlaneMirror (d : ℕ) where
  /-- The unit normal to the mirror. -/
  normal : Direction d

namespace PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-- The plane of the mirror, the points of space with no component along its normal. The mirror
passes through the origin, so these are also the directions lying in the mirror. -/
noncomputable def plane : Submodule ℝ (Space d) := (ℝ ∙ M.normal.unit)ᗮ

/-- A point of space lies in the plane of the mirror exactly when it has no component along the
normal of the mirror. -/
lemma mem_plane_iff {x : Space d} : x ∈ M.plane ↔ ⟪x, M.normal.unit⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left

/-- The directions perpendicular to the plane of the mirror are the multiples of its normal. -/
lemma orthogonal_plane : M.planeᗮ = ℝ ∙ M.normal.unit :=
  Submodule.orthogonal_orthogonal _

/-!

## B. Mirror images of points

-/

/-- The mirror image of a point of space, the reflection in the plane of the mirror. Its
component along the normal of the mirror is reversed, and its components along the mirror are
kept. -/
noncomputable def reflect : Space d ≃ₗᵢ[ℝ] Space d :=
  M.plane.reflection

/-- The mirror image of a point is the point minus twice its part along the normal of the
mirror. -/
lemma reflect_apply (x : Space d) :
    M.reflect x = x - (2 * ⟪x, M.normal.unit⟫_ℝ) • M.normal.unit := by
  simp only [reflect, plane]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℝ M.normal.norm, real_inner_comm]
  module

/-- Reflection reverses the component along the normal of the mirror. -/
lemma inner_reflect_normal (x : Space d) :
    ⟪M.reflect x, M.normal.unit⟫_ℝ = -⟪x, M.normal.unit⟫_ℝ := by
  rw [reflect_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    M.normal.norm, one_pow]
  ring

/-- Reflection keeps the component along any direction lying in the mirror. -/
lemma inner_reflect_of_mem_plane {v : Space d} (hv : v ∈ M.plane) (x : Space d) :
    ⟪v, M.reflect x⟫_ℝ = ⟪v, x⟫_ℝ := by
  rw [reflect_apply, inner_sub_right, real_inner_smul_right, M.mem_plane_iff.mp hv]
  ring

/-- Reflecting twice in the same mirror gives back the original point. -/
lemma reflect_reflect (x : Space d) : M.reflect (M.reflect x) = x :=
  Submodule.reflection_reflection _ x

/-- Two points whose components along the mirror agree differ only along its normal. -/
lemma sub_eq_inner_smul_normal {x y : Space d} (h : ∀ v ∈ M.plane, ⟪v, x⟫_ℝ = ⟪v, y⟫_ℝ) :
    x - y = ⟪x - y, M.normal.unit⟫_ℝ • M.normal.unit := by
  have hxy : x - y ∈ M.planeᗮ := fun v hv => by rw [inner_sub_right, h v hv, sub_self]
  rw [orthogonal_plane] at hxy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxy
  rw [← ha, real_inner_smul_left, real_inner_self_eq_norm_sq, M.normal.norm, one_pow, mul_one]

/-- In coordinates, the mirror image of a point is the sum of the mirror images of the basis
vectors of space, weighted by the coordinates of the point. -/
lemma reflect_apply_eq_sum (x : Space d) (i : Fin d) :
    M.reflect x i = ∑ j, M.reflect (basis j) i * x j := by
  conv_lhs => rw [← basis.sum_repr x, map_sum]
  rw [Space.sum_apply]
  simp [basis_repr_apply, mul_comm]

/-!

## C. Mirror images of field vectors

Physlib's electric field takes its values in `EuclideanSpace ℝ (Fin d)`, the components of a
vector in the standard basis of space. The mirror image of such a field vector is the mirror
image of the point of space with the same components.

-/

/-- The mirror image of an electric field vector. Field vectors and points of space are
identified through the standard basis of space. -/
noncomputable def reflectField : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  basis.repr.symm.trans (M.reflect.trans basis.repr)

/-- The mirror image of a field vector is found by reflecting the point of space with the same
components. -/
lemma reflectField_apply (E : EuclideanSpace ℝ (Fin d)) :
    M.reflectField E = basis.repr (M.reflect (basis.repr.symm E)) := rfl

/-- Reflection preserves the component of a field vector along any tangent to the mirror. -/
lemma inner_reflectField_of_mem_plane {v : Space d} (hv : v ∈ M.plane)
    (E : EuclideanSpace ℝ (Fin d)) :
    ⟪M.reflectField E, basis.repr v⟫_ℝ = ⟪E, basis.repr v⟫_ℝ := by
  rw [reflectField_apply, LinearIsometryEquiv.inner_map_map, real_inner_comm v,
    M.inner_reflect_of_mem_plane hv, ← LinearIsometryEquiv.inner_map_map basis.repr v,
    LinearIsometryEquiv.apply_symm_apply, real_inner_comm (basis.repr v)]

/-- In components, the mirror image of a field vector is the sum of the mirror images of the
basis vectors of space, weighted by the components of the field vector. -/
lemma reflectField_apply_eq_sum (E : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    M.reflectField E i = ∑ j, M.reflect (basis j) i * E j := by
  rw [reflectField_apply, basis_repr_apply, reflect_apply_eq_sum]
  rfl

end PlaneMirror

end Electromagnetism
