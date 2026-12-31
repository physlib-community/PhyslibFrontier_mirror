/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.RayLegLength.Basic
/-!

# Lateral drift in a plane-parallel cavity

## i. Overview

An oblique ray returns to the second mirror at a different point. The displacement
is parallel to both mirrors. For a vacuum plane wave satisfying the cavity conditions
with its image, the fields recur after the flight time if we also move by this
displacement. The spatial shift accounts for the difference between the ray path
length and the profile period imposed by the mirrors.

## ii. Key results

- `rayDrift_eq_zero_iff` : only normal rays close after two crossings.
- `electricField_add_imagePotential_rayDrift` : recurrence of the total electric field.
- `poyntingVector_add_imagePotential_rayDrift` : recurrence of energy flux.

## iii. Table of contents

- A. Return to the second mirror
- B. Closure and phase
- C. Recurrence of the fields
- D. Energy transport

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., sections 8.1 and 8.6 (conducting surfaces
  and resonant cavities). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open Space ContDiff ElectromagneticPotential
open scoped InnerProductSpace

variable {d : ℕ} (C : PlaneParallelCavity d)

/-!

## A. Return to the second mirror

-/

/-- The displacement after two crossings for a ray leaving the second mirror in
direction `s` towards the first mirror. At grazing incidence the formula returns
zero rather than describing a physical return. -/
noncomputable def rayDrift (s : Direction d) : Space d :=
  C.rayLegLength s • s.unit + C.rayLegLength s • (C.mirror.reflectDirection s).unit

lemma rayDrift_def (s : Direction d) : C.rayDrift s =
    C.rayLegLength s • s.unit + C.rayLegLength s • (C.mirror.reflectDirection s).unit := rfl

/-- The displacement over two crossings is parallel to the mirrors. -/
lemma rayDrift_mem_plane (s : Direction d) : C.rayDrift s ∈ C.mirror.plane := by
  rw [C.mirror.mem_plane_iff, rayDrift_def, inner_add_left, real_inner_smul_left,
    real_inner_smul_left, C.mirror.inner_reflectDirection_normal]
  ring

lemma reflect_add_rayDrift (x : Space d) (s : Direction d) :
    C.mirror.reflect (x + C.rayDrift s) = C.mirror.reflect x + C.rayDrift s := by
  rw [map_add, C.mirror.reflect_apply (C.rayDrift s),
    C.mirror.mem_plane_iff.mp (C.rayDrift_mem_plane s)]
  simp

/-- A normal ray has no lateral drift. -/
@[simp]
lemma rayDrift_normal : C.rayDrift C.mirror.normal = 0 := by
  rw [rayDrift_def, C.mirror.reflectDirection_unit, C.mirror.reflect_apply,
    real_inner_self_eq_norm_sq, C.mirror.normal.norm]
  module

variable {s : Direction d} (hs : 0 < ⟪s.unit, C.mirror.normal.unit⟫_ℝ)

include hs

/-- Any specular path from the second mirror to the first and back ends at the
starting point translated by the lateral drift. -/
lemma eq_add_rayDrift {x : Space d} (hx : x ∈ C.secondPlane) {r q : ℝ}
    (hy : x + r • s.unit ∈ C.mirror.plane)
    (hz : x + r • s.unit + q • (C.mirror.reflectDirection s).unit ∈ C.secondPlane) :
    x + r • s.unit + q • (C.mirror.reflectDirection s).unit = x + C.rayDrift s := by
  rw [(C.add_smul_mem_secondPlane_iff hs hy q).mp hz, (C.add_smul_mem_plane_iff hs hx r).mp hy,
    add_assoc, rayDrift_def]

/-!

## B. Closure and phase

-/

/-- The lateral drift is the displacement along the unfolded two-crossing path
minus twice the mirror spacing along the cavity normal. -/
lemma rayDrift_eq : C.rayDrift s =
    (2 * C.rayLegLength s) • s.unit - (2 * C.length) • C.mirror.normal.unit := by
  rw [rayDrift_def, C.mirror.reflectDirection_unit, C.mirror.reflect_apply]
  conv_rhs => rw [← C.rayLegLength_mul_inner hs]
  module

/-- A ray returns to its starting point after two crossings exactly at normal incidence. -/
lemma rayDrift_eq_zero_iff : C.rayDrift s = 0 ↔ s = C.mirror.normal := by
  refine ⟨fun h => ?_, by rintro rfl; exact C.rayDrift_normal⟩
  rw [C.rayDrift_eq hs, sub_eq_zero] at h
  have hp := C.rayLegLength_pos hs
  have hL := C.length_pos
  have he := congrArg norm h
  simp only [norm_smul, s.norm, C.mirror.normal.norm, mul_one, Real.norm_eq_abs,
    abs_of_pos (show 0 < 2 * C.rayLegLength s by positivity),
    abs_of_pos (show 0 < 2 * C.length by positivity)] at he
  rw [he] at h
  exact Direction.ext (smul_right_injective (Space d) (by positivity : 2 * C.length ≠ 0) h)

/-- The round-trip path length minus the projection of the round-trip lateral drift onto
the incident direction equals twice the cavity length projected onto that direction. -/
lemma sub_inner_rayDrift : 2 * C.rayLegLength s - ⟪C.rayDrift s, s.unit⟫_ℝ =
    2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ := by
  rw [C.rayDrift_eq hs, inner_sub_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, s.norm, real_inner_comm C.mirror.normal.unit s.unit]
  ring

/-!

## C. Recurrence of the fields

-/

variable {𝓕 : FreeSpace} {A : ElectromagneticPotential d} (P : A.IsPlaneWave 𝓕 s)
    (hA : ContDiff ℝ ∞ A) (hM : IsExtrema 𝓕 A 0)
    (h : C.SatisfiesBoundaryCondition ((A + C.mirror.imagePotential A).electricField 𝓕.c))

include P hA hM h

/-- When a plane wave and its image together satisfy both cavity boundary conditions,
the incident electric field recurs after two crossings at points shifted by the ray’s
lateral displacement over those crossings. -/
lemma electricField_rayDrift (t : Time) (x : Space d) :
    A.electricField 𝓕.c (2 * C.rayLegLength s / 𝓕.c +ᵥ t) (x + C.rayDrift s) =
      A.electricField 𝓕.c t x := by
  have hp := (C.satisfiesBoundaryCondition_add_imagePotential_iff_periodic P hA hM).mp h
  rw [P.electricField_eq_electricFunction, P.electricField_eq_electricFunction,
    Time.vadd_val, inner_add_left, mul_add, mul_div_cancel₀ _ 𝓕.c.val_ne_zero]
  refine Eq.trans (congrArg P.electricFunction ?_) (hp.sub_eq _)
  linarith [C.sub_inner_rayDrift hs]

/-- When a plane wave and its image together satisfy both cavity boundary conditions,
the incident magnetic field recurs after two crossings at points shifted by the ray’s
lateral displacement over those crossings. -/
lemma magneticFieldMatrix_rayDrift (t : Time) (x : Space d) :
    A.magneticFieldMatrix 𝓕.c (2 * C.rayLegLength s / 𝓕.c +ᵥ t) (x + C.rayDrift s) =
      A.magneticFieldMatrix 𝓕.c t x := by
  funext ⟨i, j⟩
  obtain ⟨_, hB⟩ := P.magneticFieldMatrix_eq_propogator_cross_electricField
    (hA.of_le ENat.LEInfty.out) i j
  rw [hB, hB t, C.electricField_rayDrift hs P hA hM h]

/-- When a plane wave and its image together satisfy both cavity boundary conditions,
the total electric field recurs after two crossings at points shifted by the ray’s
lateral displacement over those crossings. -/
lemma electricField_add_imagePotential_rayDrift (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).electricField 𝓕.c
      (2 * C.rayLegLength s / 𝓕.c +ᵥ t) (x + C.rayDrift s) =
      (A + C.mirror.imagePotential A).electricField 𝓕.c t x := by
  have hd := hA.differentiable (by simp)
  rw [C.mirror.electricField_add_imagePotential hd, C.mirror.electricField_add_imagePotential hd,
    C.electricField_rayDrift hs P hA hM h, C.reflect_add_rayDrift,
    C.electricField_rayDrift hs P hA hM h]

/-- When a plane wave and its image together satisfy both cavity boundary conditions,
the total magnetic field recurs after two crossings at points shifted by the ray’s
lateral displacement over those crossings. -/
lemma magneticFieldMatrix_add_imagePotential_rayDrift (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).magneticFieldMatrix 𝓕.c
      (2 * C.rayLegLength s / 𝓕.c +ᵥ t) (x + C.rayDrift s) =
      (A + C.mirror.imagePotential A).magneticFieldMatrix 𝓕.c t x := by
  have hd := hA.differentiable (by simp)
  rw [magneticFieldMatrix_add hd (C.mirror.imagePotential_differentiable hd)]
  funext ⟨i, j⟩
  simp only [Pi.add_apply, C.mirror.magneticFieldMatrix_imagePotential hd,
    C.reflect_add_rayDrift, C.magneticFieldMatrix_rayDrift hs P hA hM h]

/-!

## D. Energy transport

-/

/-- When a plane wave and its image together satisfy both cavity boundary conditions,
the total energy density recurs after two crossings at points shifted by the ray’s
lateral displacement over those crossings. -/
lemma energyDensity_add_imagePotential_rayDrift (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).energyDensity 𝓕
      (2 * C.rayLegLength s / 𝓕.c +ᵥ t) (x + C.rayDrift s) =
      (A + C.mirror.imagePotential A).energyDensity 𝓕 t x := by
  simp only [energyDensity_def, C.electricField_add_imagePotential_rayDrift hs P hA hM h,
    C.magneticFieldMatrix_add_imagePotential_rayDrift hs P hA hM h]

/-- When a plane wave and its image together satisfy both cavity boundary conditions,
the total energy flux recurs after two crossings at points shifted by the ray’s
lateral displacement over those crossings. -/
lemma poyntingVector_add_imagePotential_rayDrift (t : Time) (x : Space d) :
    (A + C.mirror.imagePotential A).poyntingVector 𝓕
      (2 * C.rayLegLength s / 𝓕.c +ᵥ t) (x + C.rayDrift s) =
      (A + C.mirror.imagePotential A).poyntingVector 𝓕 t x := by
  ext i
  simp only [poyntingVector_apply, C.electricField_add_imagePotential_rayDrift hs P hA hM h,
    C.magneticFieldMatrix_add_imagePotential_rayDrift hs P hA hM h]

end Electromagnetism.PlaneParallelCavity
