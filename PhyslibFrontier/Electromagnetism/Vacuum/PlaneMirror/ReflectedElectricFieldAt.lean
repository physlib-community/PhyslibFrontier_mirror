/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ReflectAt
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ReflectedPlaneWave
/-!

# Electric images at displaced mirrors

## i. Overview

The electric image takes the incident field at the image point and reverses its tangential
components. This construction enforces the perfect conductor boundary condition even for
arbitrary input fields. It does not by itself impose Maxwell's equations on those fields.
For a plane wave we recover specular reflection with a shift of the profile argument.

## ii. Key results

- `inner_add_reflectedElectricFieldAt_eq_zero` : cancellation at the mirror.
- `reflectedElectricFieldAt_planeWave` : the reflected profile at arbitrary incidence.
- `reflectedElectricFieldAt_reflectedElectricFieldAt` : translation after two reflections.

## iii. Table of contents

- A. Electric images
- B. Plane waves

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., sections 7.3 and 8.1 (reflection and
  perfect conductors). [ref: jackson1999classical]

-/

@[expose] public section

open Space ClassicalMechanics
open scoped InnerProductSpace

namespace Electromagnetism.PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-!

## A. Electric images

-/

/-- The electric image of an incident field `E` in a perfectly conducting mirror displaced
by a signed distance `a` along its unit normal. -/
noncomputable def reflectedElectricFieldAt (a : ℝ) (E : Time → Space d → EuclideanSpace ℝ (Fin d)) :
    Time → Space d → EuclideanSpace ℝ (Fin d) :=
  fun t x => -M.reflectField (E t (M.reflectAt a x))

variable (E : Time → Space d → EuclideanSpace ℝ (Fin d))

lemma reflectedElectricFieldAt_apply (a : ℝ) (t : Time) (x : Space d) :
    M.reflectedElectricFieldAt a E t x = -M.reflectField (E t (M.reflectAt a x)) := rfl

/-- The incident field and its electric image cancel tangentially on the displaced mirror. -/
lemma inner_add_reflectedElectricFieldAt_eq_zero {a : ℝ} (t : Time) {x : Space d}
    (hx : ⟪x, M.normal.unit⟫_ℝ = a) {v : Space d} (hv : v ∈ M.plane) :
    ⟪E t x + M.reflectedElectricFieldAt a E t x, basis.repr v⟫_ℝ = 0 := by
  rw [reflectedElectricFieldAt_apply, M.reflectAt_eq_self_iff.mpr hx, inner_add_left,
    inner_neg_left, M.inner_reflectField_of_mem_plane hv, add_neg_cancel]

/-- Two parallel reflections restore the electric polarization and translate the field
pattern by twice the signed mirror separation. -/
lemma reflectedElectricFieldAt_reflectedElectricFieldAt (a b : ℝ) (t : Time) (x : Space d) :
    M.reflectedElectricFieldAt b (M.reflectedElectricFieldAt a E) t x =
      E t (x + (2 * (a - b)) • M.normal.unit) := by
  rw [reflectedElectricFieldAt_apply, reflectedElectricFieldAt_apply, reflectAt_reflectAt,
    map_neg, neg_neg, reflectField_apply, reflectField_apply,
    LinearIsometryEquiv.symm_apply_apply, reflect_reflect, LinearIsometryEquiv.apply_symm_apply]

/-- Taking the electric image twice in the same mirror restores the incident field. -/
@[simp]
lemma reflectedElectricFieldAt_reflectedElectricFieldAt_same (a : ℝ) :
    M.reflectedElectricFieldAt a (M.reflectedElectricFieldAt a E) = E := by
  funext t x
  simp [reflectedElectricFieldAt_reflectedElectricFieldAt]

/-!

## B. Plane waves

-/

variable (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Direction d)

/-- A displaced mirror reflects a plane wave in the specular direction with a shift in
its profile argument proportional to the cosine of the angle to the normal. -/
lemma reflectedElectricFieldAt_planeWave (a : ℝ) :
    M.reflectedElectricFieldAt a (planeWave E₀ c s) =
      M.reflectedPlaneWave (fun u => E₀ (u + 2 * a * ⟪s.unit, M.normal.unit⟫_ℝ)) c s := by
  funext t x
  rw [reflectedElectricFieldAt_apply, planeWave_eq, inner_reflectAt_unit,
    reflectedPlaneWave_eq, planeWave_eq, reflectedElectricFunction_apply, add_sub_right_comm]

/-- At zero displacement the electric image is the usual reflected plane wave. -/
@[simp]
lemma reflectedElectricFieldAt_zero_planeWave :
    M.reflectedElectricFieldAt 0 (planeWave E₀ c s) = M.reflectedPlaneWave E₀ c s := by
  simp [reflectedElectricFieldAt_planeWave]

/-- A vacuum plane wave's electric image is a reflected plane wave with its profile argument
shifted by twice the mirror displacement projected onto the incident direction. -/
lemma reflectedElectricFieldAt_electricField {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : A.IsPlaneWave 𝓕 s) (a : ℝ) :
    M.reflectedElectricFieldAt a (A.electricField 𝓕.c) =
      M.reflectedPlaneWave (fun u => P.electricFunction (u + 2 * a * ⟪s.unit, M.normal.unit⟫_ℝ))
        𝓕.c s := by
  rw [← reflectedElectricFieldAt_planeWave]
  congr 1
  funext t x
  exact P.electricField_eq_electricFunction t x

end Electromagnetism.PlaneMirror
