/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.IsExtrema
public import PhyslibFrontier.Electromagnetism.Kinematics.ElectricField
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.LorentzReflection
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.NormalX
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.SatisfiesBoundaryCondition
/-!

# The image potential of a plane mirror

## i. Overview

The method of images finds the field in front of a perfectly conducting plane. To the field of
the actual sources we add the field of image sources. These sit at the mirror images of the
actual sources and have the opposite charge. In this module we apply the method to any
electromagnetic potential, static or not.

The image potential is the mirror image of the potential with its sign flipped. We take the
mirror image with `PlaneMirror.lorentzReflection`, the reflection in the mirror as a Lorentz
transformation. The electric field of the image at a point is minus the mirror image of the
original electric field at the mirror image point.

Maxwell's equations keep their form under Lorentz transformations, reflections included. So
the image of a solution of Maxwell's equations in vacuum is again a solution. The total
potential, the original plus its image, is then a solution too. On the mirror, the components
of the original and image electric fields along the mirror are equal and opposite. So the total
electric field meets the boundary condition at a perfect conductor. The total field is the
physical field only on the side of the mirror where the original field is given. Behind the
mirror, inside the conductor, the field vanishes.

For a plane wave, the image is the reflected wave. Its electric field is
`PlaneMirror.reflectedPlaneWave`, and it is a plane wave travelling in the reflected direction.
This derives the reflected wave from Maxwell's equations.

Conversely, take an incident plane wave and an outgoing plane wave, both solving Maxwell's
equations in vacuum. Suppose each is transverse at one phase. Suppose the incident field along
the mirror is not constant, and the outgoing wave does not travel in the incident direction.
Suppose also that the total electric field meets the boundary condition. Then the outgoing wave
has the electric field of the image. Its magnetic field is that of the image, up to a static
field.

## ii. Key results

- `PlaneMirror.imagePotential` : the image of an electromagnetic potential in the mirror.
- `PlaneMirror.electricField_imagePotential` : the electric field of the image.
- `PlaneMirror.electricField_add_imagePotential` : the electric field of the original potential
  plus its image.
- `PlaneMirror.magneticFieldMatrix_imagePotential` : the magnetic field of the image.
- `PlaneMirror.normalX_magneticFieldMatrix_imagePotential_zero_succ` and
  `PlaneMirror.normalX_magneticFieldMatrix_imagePotential_succ_succ` : the magnetic field of the
  image in the mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of a point `x`.
- `PlaneMirror.isExtrema_imagePotential_iff` : the image solves Maxwell's equations in vacuum
  exactly when the original potential does.
- `PlaneMirror.isExtrema_add_imagePotential` : the original potential plus its image solves
  Maxwell's equations in vacuum.
- `PlaneMirror.satisfiesBoundaryCondition_add_imagePotential` : the electric field of the
  original potential plus its image meets the boundary condition at the mirror.
- `PlaneMirror.isPlaneWave_imagePotential` : the image of a plane wave is a plane wave in the
  reflected direction, with electric field `PlaneMirror.reflectedPlaneWave`.
- `PlaneMirror.SatisfiesBoundaryCondition.electricField_eq_electricField_imagePotential` : an
  outgoing plane wave meeting the conditions above has the electric field of the image.
- `PlaneMirror.magneticFieldMatrix_eq_magneticFieldMatrix_imagePotential_add` : a plane wave in
  the reflected direction with the electric field of the image has the magnetic field of the
  image, up to a static field.

## iii. Table of contents

- A. The image potential
- B. The electric and magnetic fields of the image
  - B.1. The mirror at `x 0 = 0`
- C. Maxwell's equations for the image
- D. The boundary condition on the mirror
- E. The image of a plane wave
- F. Uniqueness of the reflected wave

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 2.1 (the method of images) and
  section 8.1 (fields at the surface of a perfect conductor). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ClassicalMechanics SpaceTime ContDiff ElectromagneticPotential
open scoped InnerProductSpace

namespace PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-!

## A. The image potential

-/

/-- The image of an electromagnetic potential in the mirror, as in the method of images. It is
the mirror image of the potential, with its sign flipped because image charges have the
opposite sign to the actual charges. -/
noncomputable def imagePotential (A : ElectromagneticPotential d) : ElectromagneticPotential d :=
  -(M.lorentzReflection • A)

lemma imagePotential_def (A : ElectromagneticPotential d) :
    M.imagePotential A = -(M.lorentzReflection • A) := rfl

lemma imagePotential_eq_neg_one_smul (A : ElectromagneticPotential d) :
    M.imagePotential A = (-1 : ℝ) • (M.lorentzReflection • A) := by
  ext1
  rw [imagePotential_def, ElectromagneticPotential.neg_val,
    ElectromagneticPotential.smul_val, neg_one_smul]

lemma imagePotential_differentiable {A : ElectromagneticPotential d} (hA : Differentiable ℝ A) :
    Differentiable ℝ (M.imagePotential A) := by
  rw [imagePotential_def]
  exact (differentiable_action _ _ hA).neg

lemma imagePotential_contDiff {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (M.imagePotential A) := by
  rw [imagePotential_def]
  exact (contDiff_action _ _ hA).neg

/-!

## B. The electric and magnetic fields of the image

-/

/-- The electric field of the image at a point is minus the mirror image of the original
electric field at the mirror image point. -/
lemma electricField_imagePotential {c : SpeedOfLight} {A : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (t : Time) (x : Space d) :
    (M.imagePotential A).electricField c t x =
      -M.reflectField (A.electricField c t (M.reflect x)) := by
  have hΛ : Differentiable ℝ (M.lorentzReflection • A) := by fun_prop
  have hI := M.imagePotential_differentiable hA
  rw [imagePotential_eq_neg_one_smul] at hI ⊢
  ext i
  rw [electricField_eq_toFieldStrength_eval _ _ _ _ hI, toFieldStrength_eval_smul _ _ _ hΛ,
    toFieldStrength_eval_equivariant _ _ hA, lorentzReflection_inv_smul]
  simp [Fintype.sum_sum_type, reflectField_apply_eq_sum,
    electricField_eq_toFieldStrength_eval A t (M.reflect x) _ hA, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The electric field of a potential plus its image. At a point, it is the original electric
field there minus the mirror image of the original field at the mirror image point. -/
lemma electricField_add_imagePotential {c : SpeedOfLight} {A : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (t : Time) (x : Space d) :
    (A + M.imagePotential A).electricField c t x =
      A.electricField c t x - M.reflectField (A.electricField c t (M.reflect x)) := by
  rw [electricField_add hA (M.imagePotential_differentiable hA), Pi.add_apply, Pi.add_apply,
    M.electricField_imagePotential hA, sub_eq_add_neg]

/-- The magnetic field of the image at a point. It is minus the mirror image of the original
magnetic field at the mirror image point, where both indices of the magnetic field matrix are
reflected. -/
lemma magneticFieldMatrix_imagePotential {c : SpeedOfLight} {A : ElectromagneticPotential d}
    (hA : Differentiable ℝ A) (t : Time) (x : Space d) (i j : Fin d) :
    (M.imagePotential A).magneticFieldMatrix c t x (i, j) =
      -∑ k, ∑ l, M.reflect (basis k) i * M.reflect (basis l) j *
        A.magneticFieldMatrix c t (M.reflect x) (k, l) := by
  have hΛ : Differentiable ℝ (M.lorentzReflection • A) := by fun_prop
  rw [imagePotential_eq_neg_one_smul, magneticFieldMatrix_eq]
  simp only
  rw [toFieldStrength_eval_smul _ _ _ hΛ, toFieldStrength_eval_equivariant _ _ hA,
    lorentzReflection_inv_smul]
  simp [Fintype.sum_sum_type, magneticFieldMatrix_eq]

/-!

### B.1. The mirror at `x 0 = 0`

The mirror `PlaneMirror.normalX` is the plane `x 0 = 0`, where `x 0` is the `x`-coordinate of a
point `x`. For this mirror the double sum in
`magneticFieldMatrix_imagePotential` has a single term. The index `0` is along the normal of the
mirror and is reversed. The indices `i.succ` are along the mirror and are kept.

-/

/-- For the mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of a point `x`, the entry
`(0, i.succ)` of the magnetic field matrix of the image is the same entry of the original magnetic
field matrix at the mirror image point. The index `0` is along the normal of the mirror, and
`i.succ` is its `i`-th direction along the mirror. The reversed index `0` and the overall minus
sign of the image cancel. -/
lemma normalX_magneticFieldMatrix_imagePotential_zero_succ {c : SpeedOfLight}
    {A : ElectromagneticPotential d.succ} (hA : Differentiable ℝ A) (t : Time) (x : Space d.succ)
    (i : Fin d) :
    (normalX.imagePotential A).magneticFieldMatrix c t x (0, i.succ) =
      A.magneticFieldMatrix c t (normalX.reflect x) (0, i.succ) := by
  rw [magneticFieldMatrix_imagePotential _ hA]
  simp [normalX_reflect_apply_zero, normalX_reflect_apply_succ, basis_apply]

/-- For the mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of a point `x`, the entry
`(i.succ, j.succ)` of the magnetic field matrix of the image is minus the same entry of the
original magnetic field matrix at the mirror image point. The indices `i.succ` and `j.succ` are
the `i`-th and `j`-th directions along the mirror. Both are kept by the reflection, so only the
overall minus sign of the image remains. -/
lemma normalX_magneticFieldMatrix_imagePotential_succ_succ {c : SpeedOfLight}
    {A : ElectromagneticPotential d.succ} (hA : Differentiable ℝ A) (t : Time) (x : Space d.succ)
    (i j : Fin d) :
    (normalX.imagePotential A).magneticFieldMatrix c t x (i.succ, j.succ) =
      -A.magneticFieldMatrix c t (normalX.reflect x) (i.succ, j.succ) := by
  rw [magneticFieldMatrix_imagePotential _ hA]
  simp [normalX_reflect_apply_succ, basis_apply]

/-!

## C. Maxwell's equations for the image

-/

/-- Maxwell's equations in vacuum keep their form under reflections. So the image potential
solves them exactly when the original potential does. -/
lemma isExtrema_imagePotential_iff {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ ∞ A) : IsExtrema 𝓕 (M.imagePotential A) 0 ↔ IsExtrema 𝓕 A 0 := by
  have hneg := isExtrema_neg_iff (𝓕 := 𝓕) (A := M.lorentzReflection • A)
    (contDiff_action _ _ hA) (J := 0) contDiff_zero_fun
  rw [neg_zero] at hneg
  rw [imagePotential_def, hneg,
    ← isExtrema_lorentzGroup_apply_iff A hA 0 contDiff_zero_fun M.lorentzReflection]
  simp only [Pi.zero_apply, smul_zero]
  rfl

/-- If a potential solves Maxwell's equations in vacuum, so does the potential plus its
image. -/
lemma isExtrema_add_imagePotential {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ ∞ A) (h : IsExtrema 𝓕 A 0) : IsExtrema 𝓕 (A + M.imagePotential A) 0 := by
  have h0 : ContDiff ℝ ∞ (0 : LorentzCurrentDensity d) := contDiff_zero_fun
  have h' := IsExtrema.add hA (M.imagePotential_contDiff hA) h0 h0 h
    ((M.isExtrema_imagePotential_iff hA).mpr h)
  rwa [add_zero] at h'

/-!

## D. The boundary condition on the mirror

-/

/-- The electric field of a potential plus its image meets the boundary condition at the
mirror. On the mirror, the components of the image field along the mirror are equal and
opposite to those of the original field. -/
lemma satisfiesBoundaryCondition_add_imagePotential {c : SpeedOfLight}
    {A : ElectromagneticPotential d} (hA : Differentiable ℝ A) :
    M.SatisfiesBoundaryCondition ((A + M.imagePotential A).electricField c) := by
  intro t x hx v hv
  have hRx : M.reflect x = x := Submodule.reflection_mem_subspace_eq_self hx
  rw [M.electricField_add_imagePotential hA, hRx, inner_sub_left, reflectField_apply,
    LinearIsometryEquiv.inner_map_map, real_inner_comm v, M.inner_reflect_of_mem_plane hv,
    ← LinearIsometryEquiv.inner_map_map basis.repr v, LinearIsometryEquiv.apply_symm_apply,
    real_inner_comm (basis.repr v), sub_self]

/-!

## E. The image of a plane wave

-/

/-- The electric field of the image of a plane wave is that of the reflected plane wave. -/
lemma electricField_imagePotential_eq_reflectedPlaneWave {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d} (P : A.IsPlaneWave 𝓕 s)
    (hA : Differentiable ℝ A) :
    (M.imagePotential A).electricField 𝓕.c = M.reflectedPlaneWave P.electricFunction 𝓕.c s := by
  funext t x
  rw [M.electricField_imagePotential hA, P.electricField_eq_electricFunction,
    reflectedPlaneWave_eq, planeWave_eq, reflectedElectricFunction_apply, reflectDirection_unit,
    ← M.reflect.inner_map_map x, reflect_reflect]

/-- The image of a plane wave is a plane wave travelling in the reflected direction. -/
lemma isPlaneWave_imagePotential {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {s : Direction d} (P : A.IsPlaneWave 𝓕 s) (hA : Differentiable ℝ A) :
    (M.imagePotential A).IsPlaneWave 𝓕 (M.reflectDirection s) := by
  refine ⟨⟨_, M.electricField_imagePotential_eq_reflectedPlaneWave P hA⟩,
    ⟨fun u ij => -∑ k, ∑ l, M.reflect (basis k) ij.1 * M.reflect (basis l) ij.2 *
      P.magneticFunction u (k, l), fun t x => ?_⟩⟩
  funext ij
  rw [M.magneticFieldMatrix_imagePotential hA, reflectDirection_unit,
    ← M.reflect.inner_map_map x, reflect_reflect]
  simp only [P.magneticFieldMatrix_eq_magneticFunction]

/-!

## F. Uniqueness of the reflected wave

The method of images gives one reflected wave. For plane waves, Maxwell's equations in vacuum
and the boundary condition allow no other, apart from static fields. Take an incident plane wave
and any outgoing plane wave. Suppose they solve Maxwell's equations in vacuum, and their total
electric field meets the boundary condition. Suppose the incident field along the mirror is not
constant. Suppose the outgoing wave does not travel in the incident direction. Then it travels
in the reflected direction, by `SatisfiesBoundaryCondition.eq_reflectDirection_of_isPlaneWave`.
Suppose also that each wave is transverse at one phase. We show that the electric field of the
outgoing wave is that of the image potential. Its magnetic field is then that of the image, up
to a static field.

-/

/-- The reflected wave has the electric field of the image of the incident wave. The potential
`A` is the incident wave, travelling in the direction `s`. The potential `A'` is an outgoing
wave, travelling in the direction `s'`. Both solve Maxwell's equations in vacuum. Their total
electric field meets the boundary condition at the mirror `M`. The component of the incident
field along a vector `v` along the mirror differs at the phases `u₁` and `u₂`. The outgoing wave
does not travel in the incident direction. Each wave is transverse at one phase, `u₀` for the
incident wave and `u₀'` for the outgoing wave. Then `A'.electricField 𝓕.c` is the electric field
of `M.imagePotential A`. Here `𝓕.c` is the speed of light, and `P.electricFunction` the incident
electric field as a function of the phase. -/
lemma SatisfiesBoundaryCondition.electricField_eq_electricField_imagePotential
    {𝓕 : FreeSpace} {A A' : ElectromagneticPotential d} {s s' : Direction d}
    (hA : ContDiff ℝ ∞ A) (hA' : ContDiff ℝ ∞ A') (hM : IsExtrema 𝓕 A 0)
    (hM' : IsExtrema 𝓕 A' 0) (P : A.IsPlaneWave 𝓕 s) (P' : A'.IsPlaneWave 𝓕 s')
    (h : M.SatisfiesBoundaryCondition (A.electricField 𝓕.c + A'.electricField 𝓕.c))
    {v : Space d} (hv : v ∈ M.plane) {u₁ u₂ : ℝ}
    (hE : ⟪P.electricFunction u₁, basis.repr v⟫_ℝ ≠ ⟪P.electricFunction u₂, basis.repr v⟫_ℝ)
    (hs : s' ≠ s) {u₀ u₀' : ℝ} (h₀ : ⟪P.electricFunction u₀, basis.repr s.unit⟫_ℝ = 0)
    (h₁ : ⟪P'.electricFunction u₀', basis.repr s'.unit⟫_ℝ = 0) :
    A'.electricField 𝓕.c = (M.imagePotential A).electricField 𝓕.c := by
  obtain rfl := h.eq_reflectDirection_of_isPlaneWave P P' hv hE hs
  have hn : ⟪s.unit, M.normal.unit⟫_ℝ ≠ 0 := fun hn => hs <| Direction.ext <| by
    rw [reflectDirection_unit, reflect_apply, hn, mul_zero, zero_smul, sub_zero]
  rw [h.electricField_eq_reflectedPlaneWave hA hA' hM hM' P P' hn h₀ h₁,
    M.electricField_imagePotential_eq_reflectedPlaneWave P (hA.differentiable (by simp))]

/-- A plane wave in the reflected direction with the electric field of the image has, up to a
static field, the magnetic field of the image. The potential `A` is the incident wave,
travelling in the direction `s`. The potential `A'` is a wave travelling in the reflected
direction `M.reflectDirection s`, whose electric field is that of `M.imagePotential A`. Then the
magnetic field matrix of `A'` is that of `M.imagePotential A` plus a constant matrix `B₀`. Here
`𝓕.c` is the speed of light, `t` the time and `x` the point. -/
lemma magneticFieldMatrix_eq_magneticFieldMatrix_imagePotential_add {𝓕 : FreeSpace}
    {A A' : ElectromagneticPotential d} {s : Direction d} (hA : ContDiff ℝ ∞ A)
    (hA' : ContDiff ℝ 2 A') (P : A.IsPlaneWave 𝓕 s)
    (P' : A'.IsPlaneWave 𝓕 (M.reflectDirection s))
    (hE : A'.electricField 𝓕.c = (M.imagePotential A).electricField 𝓕.c) :
    ∃ B₀ : Fin d × Fin d → ℝ, ∀ t x,
      A'.magneticFieldMatrix 𝓕.c t x = (M.imagePotential A).magneticFieldMatrix 𝓕.c t x + B₀ :=
  IsPlaneWave.magneticFieldMatrix_eq_add_const_of_electricField_eq
    (M.isPlaneWave_imagePotential P (hA.differentiable (by simp))) P'
    ((M.imagePotential_contDiff hA).of_le ENat.LEInfty.out) hA' hE

end PlaneMirror

end Electromagnetism
