/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.IsPlaneWave
public import PhyslibFrontier.SpaceAndTime.Space.Direction
/-!

# Plane mirrors

## i. Overview

A plane mirror is a flat, perfectly conducting surface. We take it to be the plane through the
origin perpendicular to a unit normal. Inside a perfect conductor the electric field
vanishes. Faraday's law then forces the component of the electric field along the surface of
the conductor to vanish on it. Here we take this boundary condition as given; deriving it
from Maxwell's equations is left for later work.

In this module we show how a plane mirror reflects a plane wave in `d` dimensions.
The reflected wave travels in the mirror image of the incident direction. Its normal
component is reversed and its components along the mirror are kept, which is the law of
reflection: the angle of reflection equals the angle of incidence. The electric field of
the reflected wave is the mirror image of the incident field with its sign flipped.

On the mirror the incident and reflected waves have the same phase. Their total electric
field therefore has no component along the mirror, which is the boundary condition at a
perfect conductor. For the plane waves of `ElectromagneticPotential.IsPlaneWave` this is
`PlaneMirror.inner_electricField_add_reflectedPlaneWave_eq_zero`.

The converse, that the boundary condition determines the reflected wave, is shown in
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.SatisfiesBoundaryCondition`.

## ii. Key results

- `PlaneMirror` : a flat mirror, given by its unit normal.
- `PlaneMirror.plane` : the plane of the mirror.
- `PlaneMirror.reflect` : the mirror image of a point of space.
- `PlaneMirror.reflectDirection` : the direction of the reflected wave.
- `PlaneMirror.law_of_reflection` : the law of reflection.
- `PlaneMirror.reflectedElectricFunction` : the electric field profile of the reflected wave.
- `PlaneMirror.reflectedPlaneWave` : the electric field of the reflected wave.
- `PlaneMirror.inner_planeWave_add_reflectedPlaneWave_eq_zero` : on the mirror the total
  electric field has no component along the mirror.
- `PlaneMirror.inner_electricField_add_reflectedPlaneWave_eq_zero` : the same for the plane
  waves of `ElectromagneticPotential.IsPlaneWave`.

## iii. Table of contents

- A. The plane mirror
- B. Mirror images of points
- C. The law of reflection
- D. The reflected wave
- E. The boundary condition on the mirror
  - E.1. Plane waves of an electromagnetic potential

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 7.3 (law of reflection from the
  matching of phases on the surface) and section 8.1 (fields at the surface of a perfect
  conductor). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ClassicalMechanics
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

/-- The plane of the mirror: the points of space with no component along its normal. The mirror
passes through the origin, so these are also the directions lying in the mirror. -/
noncomputable def plane : Submodule ℝ (Space d) := (ℝ ∙ M.normal.unit)ᗮ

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

/-!

## C. The law of reflection

-/

/-- The direction of the wave reflected by the mirror, the mirror image of the direction of
the incident wave. -/
noncomputable def reflectDirection (s : Direction d) : Direction d where
  unit := M.reflect s.unit
  norm := by rw [LinearIsometryEquiv.norm_map, s.norm]

lemma reflectDirection_unit (s : Direction d) :
    (M.reflectDirection s).unit = M.reflect s.unit := rfl

/-- The reflected direction makes the same angle with the mirror as the incident direction,
on the other side of the normal: its component along the normal is reversed. -/
lemma inner_reflectDirection_normal (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ :=
  M.inner_reflect_normal s.unit

/-- The reflected direction lies in the plane of incidence: its component along the mirror is
that of the incident direction. -/
lemma reflectDirection_sub_inner_normal (s : Direction d) :
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit := by
  rw [inner_reflectDirection_normal, reflectDirection_unit, reflect_apply]
  module

/-- The law of reflection. The component of the reflected direction along the normal is
reversed, and its component along the mirror is kept. So the angle of reflection equals the
angle of incidence, and the reflected direction lies in the plane of incidence. Jackson,
section 7.3, derives it from the matching of phases on the surface. That derivation is carried
out in `SatisfiesBoundaryCondition.eq_reflectDirection`. -/
lemma law_of_reflection (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ ∧
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit :=
  ⟨M.inner_reflectDirection_normal s, M.reflectDirection_sub_inner_normal s⟩

/-- Two directions whose components along the mirror agree are either equal or mirror images of
each other. -/
lemma eq_or_eq_reflectDirection {s s' : Direction d}
    (h : ∀ x ∈ M.plane, ⟪x, s'.unit⟫_ℝ = ⟪x, s.unit⟫_ℝ) :
    s' = s ∨ s' = M.reflectDirection s := by
  have hd := M.sub_eq_inner_smul_normal h
  set a := ⟪s'.unit - s.unit, M.normal.unit⟫_ℝ
  have hs' : s'.unit = s.unit + a • M.normal.unit := by rw [← hd, add_sub_cancel]
  have hn := norm_add_sq_real s.unit (a • M.normal.unit)
  rw [← hs', s'.norm, s.norm, norm_smul, M.normal.norm, real_inner_smul_right, mul_one,
    Real.norm_eq_abs, sq_abs] at hn
  have ha : a * (a + 2 * ⟪s.unit, M.normal.unit⟫_ℝ) = 0 := by linarith
  refine (mul_eq_zero.mp ha).imp (fun h0 => Direction.ext ?_) (fun h0 => Direction.ext ?_)
  · rw [hs', h0, zero_smul, add_zero]
  · rw [hs', eq_neg_of_add_eq_zero_left h0, reflectDirection_unit, reflect_apply, neg_smul,
      sub_eq_add_neg]

/-- On the mirror, a plane wave travelling in the reflected direction has the same phase as
one travelling in the incident direction. -/
lemma planeWave_reflectDirection_of_mem_plane (f₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Direction d) (t : Time) {x : Space d} (hx : x ∈ M.plane) :
    planeWave f₀ c (M.reflectDirection s) t x = planeWave f₀ c s t x := by
  rw [planeWave_eq, planeWave_eq, reflectDirection_unit, M.inner_reflect_of_mem_plane hx]

/-!

## D. The reflected wave

-/

/-- The mirror image of an electric field vector. Field vectors and points of space are
identified through the standard basis of space. -/
noncomputable def reflectField : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  basis.repr.symm.trans (M.reflect.trans basis.repr)

lemma reflectField_apply (E : EuclideanSpace ℝ (Fin d)) :
    M.reflectField E = basis.repr (M.reflect (basis.repr.symm E)) := rfl

/-- The electric field profile of the wave reflected by the mirror. It is the mirror image of
the incident profile with its sign flipped, so the components along the mirror change sign
and the component along the normal is kept. -/
noncomputable def reflectedElectricFunction (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  fun u => -M.reflectField (E₀ u)

lemma reflectedElectricFunction_apply (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    M.reflectedElectricFunction E₀ u = -M.reflectField (E₀ u) := rfl

/-- The electric field of the wave reflected by the mirror, when the incident plane wave has
electric field profile `E₀`, speed `c` and direction `s`. -/
noncomputable def reflectedPlaneWave (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Direction d) : Time → Space d → EuclideanSpace ℝ (Fin d) :=
  planeWave (M.reflectedElectricFunction E₀) c (M.reflectDirection s)

lemma reflectedPlaneWave_eq (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Direction d) :
    M.reflectedPlaneWave E₀ c s =
      planeWave (M.reflectedElectricFunction E₀) c (M.reflectDirection s) := rfl

/-- The reflected wave is transverse whenever the incident wave is. The component of the
reflected field along its direction of travel is minus the component of the incident field
along the incident direction. -/
lemma inner_reflectedElectricFunction_reflectDirection (E₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (s : Direction d) (u : ℝ) :
    ⟪M.reflectedElectricFunction E₀ u, basis.repr (M.reflectDirection s).unit⟫_ℝ =
      -⟪E₀ u, basis.repr s.unit⟫_ℝ := by
  rw [reflectedElectricFunction_apply, reflectField_apply, reflectDirection_unit,
    inner_neg_left, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    ← LinearIsometryEquiv.inner_map_map basis.repr, LinearIsometryEquiv.apply_symm_apply]

/-!

## E. The boundary condition on the mirror

-/

/-- On the mirror, the total electric field of an incident plane wave and its reflected wave
has no component along the mirror. This is the boundary condition at the surface of a perfect
conductor, Jackson, section 8.1. -/
lemma inner_planeWave_add_reflectedPlaneWave_eq_zero (E₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (s : Direction d) (t : Time) {x : Space d} (hx : x ∈ M.plane) {v : Space d}
    (hv : v ∈ M.plane) :
    ⟪planeWave E₀ c s t x + M.reflectedPlaneWave E₀ c s t x, basis.repr v⟫_ℝ = 0 := by
  rw [reflectedPlaneWave_eq, M.planeWave_reflectDirection_of_mem_plane _ _ _ _ hx,
    planeWave_eq, planeWave_eq, reflectedElectricFunction_apply, reflectField_apply,
    ← sub_eq_add_neg, ← LinearIsometryEquiv.apply_symm_apply basis.repr (E₀ _),
    LinearIsometryEquiv.symm_apply_apply, ← map_sub, LinearIsometryEquiv.inner_map_map,
    real_inner_comm, inner_sub_right, M.inner_reflect_of_mem_plane hv, sub_self]

/-!

### E.1. Plane waves of an electromagnetic potential

-/

/-- For an electromagnetic plane wave travelling in vacuum, the total electric field of the
wave and its reflection from the mirror has no component along the mirror, on the mirror. -/
lemma inner_electricField_add_reflectedPlaneWave_eq_zero {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d} (P : A.IsPlaneWave 𝓕 s) (t : Time)
    {x : Space d} (hx : x ∈ M.plane) {v : Space d} (hv : v ∈ M.plane) :
    ⟪A.electricField 𝓕.c t x + M.reflectedPlaneWave P.electricFunction 𝓕.c s t x,
      basis.repr v⟫_ℝ = 0 := by
  rw [P.electricField_eq_electricFunction]
  exact M.inner_planeWave_add_reflectedPlaneWave_eq_zero P.electricFunction 𝓕.c s t hx hv

end PlaneMirror

end Electromagnetism
