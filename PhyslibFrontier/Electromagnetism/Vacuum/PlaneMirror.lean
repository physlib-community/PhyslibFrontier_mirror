/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.IsPlaneWave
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

We do not yet show that this reflected wave is the only one meeting the boundary
condition.

## ii. Key results

- `PlaneMirror` : a flat mirror, given by its unit normal.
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

/-!

## B. Mirror images of points

-/

/-- The mirror image of a point of space, the reflection in the plane of the mirror. Its
component along the normal of the mirror is reversed, and its components along the mirror are
kept. -/
noncomputable def reflect : Space d ≃ₗᵢ[ℝ] Space d :=
  (ℝ ∙ M.normal.unit)ᗮ.reflection

lemma reflect_apply (x : Space d) :
    M.reflect x = x - (2 * ⟪x, M.normal.unit⟫_ℝ) • M.normal.unit := by
  rw [reflect, Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℝ M.normal.norm, real_inner_comm]
  module

/-- Reflection reverses the component along the normal of the mirror. -/
lemma inner_reflect_normal (x : Space d) :
    ⟪M.reflect x, M.normal.unit⟫_ℝ = -⟪x, M.normal.unit⟫_ℝ := by
  rw [reflect_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    M.normal.norm, one_pow]
  ring

/-- Reflection keeps the component along any direction lying in the mirror. -/
lemma inner_reflect_of_inner_normal_eq_zero {v : Space d}
    (hv : ⟪v, M.normal.unit⟫_ℝ = 0) (x : Space d) :
    ⟪v, M.reflect x⟫_ℝ = ⟪v, x⟫_ℝ := by
  rw [reflect_apply, inner_sub_right, real_inner_smul_right, hv]
  ring

/-- Reflecting twice in the same mirror gives back the original point. -/
lemma reflect_reflect (x : Space d) : M.reflect (M.reflect x) = x :=
  Submodule.reflection_reflection _ x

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
section 7.3, derives it from the matching of phases on the surface, as in
`planeWave_reflectDirection_of_inner_normal_eq_zero`. -/
lemma law_of_reflection (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ ∧
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit :=
  ⟨M.inner_reflectDirection_normal s, M.reflectDirection_sub_inner_normal s⟩

/-- On the mirror, a plane wave travelling in the reflected direction has the same phase as
one travelling in the incident direction. -/
lemma planeWave_reflectDirection_of_inner_normal_eq_zero
    (f₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Direction d) (t : Time) {x : Space d}
    (hx : ⟪x, M.normal.unit⟫_ℝ = 0) :
    planeWave f₀ c (M.reflectDirection s) t x = planeWave f₀ c s t x := by
  rw [planeWave_eq, planeWave_eq, reflectDirection_unit,
    M.inner_reflect_of_inner_normal_eq_zero hx]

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
    (c : ℝ) (s : Direction d) (t : Time) {x : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0)
    {v : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) :
    ⟪planeWave E₀ c s t x + M.reflectedPlaneWave E₀ c s t x, basis.repr v⟫_ℝ = 0 := by
  rw [reflectedPlaneWave_eq, M.planeWave_reflectDirection_of_inner_normal_eq_zero _ _ _ _ hx,
    planeWave_eq, planeWave_eq, reflectedElectricFunction_apply, reflectField_apply,
    ← sub_eq_add_neg, ← LinearIsometryEquiv.apply_symm_apply basis.repr (E₀ _),
    LinearIsometryEquiv.symm_apply_apply, ← map_sub, LinearIsometryEquiv.inner_map_map,
    real_inner_comm, inner_sub_right, M.inner_reflect_of_inner_normal_eq_zero hv, sub_self]

/-!

### E.1. Plane waves of an electromagnetic potential

-/

/-- For an electromagnetic plane wave travelling in vacuum, the total electric field of the
wave and its reflection from the mirror has no component along the mirror, on the mirror. -/
lemma inner_electricField_add_reflectedPlaneWave_eq_zero {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d} (P : A.IsPlaneWave 𝓕 s) (t : Time)
    {x : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0)
    {v : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) :
    ⟪A.electricField 𝓕.c t x + M.reflectedPlaneWave P.electricFunction 𝓕.c s t x,
      basis.repr v⟫_ℝ = 0 := by
  rw [P.electricField_eq_electricFunction]
  exact M.inner_planeWave_add_reflectedPlaneWave_eq_zero P.electricFunction 𝓕.c s t hx hv

end PlaneMirror

end Electromagnetism
