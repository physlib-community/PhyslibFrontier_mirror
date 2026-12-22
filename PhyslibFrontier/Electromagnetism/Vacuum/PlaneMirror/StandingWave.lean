/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.HarmonicWave
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ImagePotential
/-!

# The standing wave in front of a plane mirror

## i. Overview

A harmonic wave falling straight onto a plane mirror is reflected back along its own path. The
incident and reflected waves together form a standing wave. In this module we work this out
for Physlib's harmonic wave `ElectromagneticPotential.harmonicWaveX`, which travels along the
`x`-axis. The `x`-coordinate of a point `x` is `x 0`. The mirror is the plane `x 0 = 0`, with
its normal along the `x`-axis.

We use the method of images from
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ImagePotential`. The standing wave is the
harmonic wave plus its image in the mirror. So it solves Maxwell's equations in vacuum and meets
the boundary condition on the mirror. It is the physical field on the side `x 0 < 0` of the
mirror, where the incident wave comes from.

Write `k` for the wave number and `𝓕.c` for the speed of light. Write `E₀ i` and `φ i` for the
amplitude and phase of the `i`-th component of the incident electric field along the mirror.
Write `t.val` for the time `t` as a real number. The electric field of the standing wave has no
component `0`, along the `x`-axis. Its component `i.succ`, the `i`-th component along the mirror,
is `2 * E₀ i * sin (k * 𝓕.c * t.val + φ i) * sin (k * x 0)`. It is a
function of time times a function of position. So the electric field vanishes at all times on
the planes `k * x 0 = m * π`, for integers `m`. These are the nodes of the standing wave, half a
wavelength apart. When the incident field is not zero, these are the only planes on which the
electric field vanishes at all times.

A second mirror can only be placed where the electric field vanishes at all times. So a second
mirror a distance `L` in front of the first, on the plane `x 0 = -L`, is possible exactly when
`k * L = m * π` for an integer `m`. This is the same as the node condition at `x 0 = -L`, since
`-m` is an integer when `m` is. It is the condition for the modes of a cavity made of two
parallel mirrors.

We describe the magnetic field by Physlib's magnetic field matrix, which works in any number of
dimensions. Its entries `(0, i.succ)` pair the normal of the mirror with the `i`-th direction
along the mirror. Its entries `(i.succ, j.succ)` pair two directions along the mirror. In three
dimensions the first give, up to sign, the components of the magnetic field vector along the
mirror. The second give its component along the normal. For the standing wave the entries
`(i.succ, j.succ)` are zero. The entry `(0, i.succ)` is
`-2 * E₀ i / 𝓕.c * cos (k * 𝓕.c * t.val + φ i) * cos (k * x 0)`. Compared with the electric
field, the sines are replaced by cosines. So the magnetic field is a quarter period out of step
with the electric field in time, and a quarter wavelength in space. On the nodes of the electric
field, the mirror included, the magnetic field has its antinodes. There its amplitude is twice
that of the incident magnetic field.

## ii. Key results

- `PlaneMirror.standingWaveX` : the harmonic wave plus its image in the mirror
  `PlaneMirror.normalX` at `x 0 = 0`.
- `PlaneMirror.standingWaveX_isExtrema` : the standing wave solves Maxwell's equations in vacuum.
- `PlaneMirror.standingWaveX_satisfiesBoundaryCondition` : it meets the boundary condition on
  the mirror.
- `PlaneMirror.standingWaveX_electricField_succ` : the components of its electric field along
  the mirror.
- `PlaneMirror.standingWaveX_electricField_eq_zero_iff` : the electric field vanishes at all
  times exactly on the planes `k * x 0 = m * π`.
- `PlaneMirror.standingWaveX_magneticFieldMatrix_succ_succ` : the entries `(i.succ, j.succ)` of
  its magnetic field matrix are zero.
- `PlaneMirror.standingWaveX_magneticFieldMatrix_zero_succ` : the entries `(0, i.succ)` of its
  magnetic field matrix.
- `PlaneMirror.standingWaveX_magneticFieldMatrix_zero_succ_of_mul_eq_int_mul_pi` : on the nodes
  of the electric field the magnetic field has its antinodes.

## iii. Table of contents

- A. The standing wave
- B. Maxwell's equations and the boundary condition
- C. The electric field of the standing wave
- D. The nodes of the electric field
- E. The magnetic field of the standing wave

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 2.1 (the method of images),
  section 8.1 (fields at the surface of a perfect conductor) and section 8.7 (resonant
  cavities: standing waves between two conducting end faces, with `k d = p π` for end faces a
  distance `d` apart). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ClassicalMechanics ElectromagneticPotential
open scoped InnerProductSpace

namespace PlaneMirror

variable {d : ℕ}

/-!

## A. The standing wave

-/

/-- The standing wave in front of the mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of
a point `x`. It is Physlib's harmonic wave
travelling along the `x`-axis, with wave number `k`, amplitudes `E₀` and phases `φ`, plus its
image in the mirror. The image is the reflected wave, travelling back along the `x`-axis. -/
noncomputable def standingWaveX (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) :
    ElectromagneticPotential d.succ :=
  harmonicWaveX 𝓕 k E₀ φ + normalX.imagePotential (harmonicWaveX 𝓕 k E₀ φ)

lemma standingWaveX_def (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) :
    standingWaveX 𝓕 k E₀ φ =
      harmonicWaveX 𝓕 k E₀ φ + normalX.imagePotential (harmonicWaveX 𝓕 k E₀ φ) := rfl

/-!

## B. Maxwell's equations and the boundary condition

-/

/-- The standing wave solves Maxwell's equations in vacuum. -/
lemma standingWaveX_isExtrema (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) :
    IsExtrema 𝓕 (standingWaveX 𝓕 k E₀ φ) 0 :=
  normalX.isExtrema_add_imagePotential (harmonicWaveX_contDiff _ 𝓕 k E₀ φ)
    (harmonicWaveX_isExtrema 𝓕 k hk E₀ φ)

/-- The electric field of the standing wave meets the boundary condition on the mirror. -/
lemma standingWaveX_satisfiesBoundaryCondition (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) :
    normalX.SatisfiesBoundaryCondition ((standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c) :=
  normalX.satisfiesBoundaryCondition_add_imagePotential (harmonicWaveX_differentiable 𝓕 k E₀ φ)

/-!

## C. The electric field of the standing wave

-/

/-- The component `0` of the electric field of the standing wave, along the `x`-axis, is zero.
The `x`-axis is the direction of travel of the incident and reflected waves. -/
lemma standingWaveX_electricField_zero (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) (t : Time)
    (x : Space d.succ) : (standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x 0 = 0 := by
  rw [standingWaveX_def,
    normalX.electricField_add_imagePotential (harmonicWaveX_differentiable 𝓕 k E₀ φ),
    PiLp.sub_apply, normalX_reflectField_apply_zero, harmonicWaveX_electricField_zero,
    harmonicWaveX_electricField_zero, neg_zero, sub_zero]

/-- The component `i.succ` of the electric field of the standing wave, its `i`-th component
along the mirror, is a function of time times a function of position:
`2 * E₀ i * sin (k * 𝓕.c * t.val + φ i) * sin (k * x 0)`.
Here `k` is the wave number, and `E₀ i` and `φ i` are the amplitude and phase of the `i`-th
component of the incident field along the mirror. `𝓕.c` is the speed of light, `t.val` is the
time `t` as a real number, and `x 0` is the `x`-coordinate of the point `x`. -/
lemma standingWaveX_electricField_succ (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) (i : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x i.succ =
      2 * E₀ i * Real.sin (k * 𝓕.c * t.val + φ i) * Real.sin (k * x 0) := by
  rw [standingWaveX_def,
    normalX.electricField_add_imagePotential (harmonicWaveX_differentiable 𝓕 k E₀ φ),
    PiLp.sub_apply, normalX_reflectField_apply_succ,
    harmonicWaveX_electricField_succ _ _ hk, harmonicWaveX_electricField_succ _ _ hk,
    normalX_reflect_apply_zero]
  have h₁ := Real.cos_sub (k * 𝓕.c * t.val + φ i) (k * x 0)
  have h₂ := Real.cos_add (k * 𝓕.c * t.val + φ i) (k * x 0)
  rw [show k * 𝓕.c * t.val + φ i - k * x 0 = k * 𝓕.c * t.val - k * x 0 + φ i by ring] at h₁
  rw [show k * 𝓕.c * t.val + φ i + k * x 0 = k * 𝓕.c * t.val - k * -x 0 + φ i by ring] at h₂
  rw [h₁, h₂]
  ring

/-!

## D. The nodes of the electric field

-/

/-- The nodes of the standing wave. On the planes `k * x 0 = m * π`, for integers `m`, the
electric field vanishes at all times. Here `k` is the wave number of the incident wave and `x 0`
is the `x`-coordinate of the point `x`. The nodes are half a wavelength apart, and include the
mirror itself. -/
lemma standingWaveX_electricField_eq_zero_of_mul_eq_int_mul_pi (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ} (hx : k * x 0 = m * Real.pi)
    (t : Time) :
    (standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x = 0 := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [standingWaveX_electricField_zero, PiLp.zero_apply]
  · rw [standingWaveX_electricField_succ _ hk, hx, Real.sin_int_mul_pi, mul_zero,
      PiLp.zero_apply]

/-- When the incident field is not zero, the nodes are the only places where the electric field
of the standing wave vanishes at all times: it vanishes at all times at the point `x` exactly
when `k * x 0 = m * π` for an integer `m`. Here `k` is the wave number of the incident wave and
`x 0` is the `x`-coordinate of the point `x`. So a second mirror a distance `L` in front of the
first, on the plane `x 0 = -L`, is possible exactly when `k * L = m * π` for an integer `m`. This
is the condition for the modes of a cavity of two parallel mirrors. -/
lemma standingWaveX_electricField_eq_zero_iff (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    {E₀ : Fin d → ℝ} (hE₀ : E₀ ≠ 0) (φ : Fin d → ℝ) (x : Space d.succ) :
    (∀ t, (standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x = 0) ↔
      ∃ m : ℤ, k * x 0 = m * Real.pi := by
  refine ⟨fun h => ?_, fun ⟨m, hx⟩ =>
    standingWaveX_electricField_eq_zero_of_mul_eq_int_mul_pi 𝓕 hk E₀ φ hx⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hE₀
  have hkc : k * 𝓕.c.val ≠ 0 := mul_ne_zero hk 𝓕.c.val_ne_zero
  have ht := congrArg (· i.succ) (h ⟨(Real.pi / 2 - φ i) / (k * 𝓕.c.val)⟩)
  simp only [standingWaveX_electricField_succ _ hk, PiLp.zero_apply] at ht
  rw [mul_div_cancel₀ _ hkc, sub_add_cancel, Real.sin_pi_div_two, mul_one] at ht
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp
    ((mul_eq_zero.mp ht).resolve_left (mul_ne_zero two_ne_zero hi))
  exact ⟨m, hm.symm⟩

/-!

## E. The magnetic field of the standing wave

-/

/-- The entries `(i.succ, j.succ)` of the magnetic field matrix of the standing wave, pairing
two directions along the mirror, are zero. In three dimensions this says the magnetic field has
no component along the normal of the mirror, as at the surface of a perfect conductor. -/
lemma standingWaveX_magneticFieldMatrix_succ_succ (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) (i j : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (i.succ, j.succ) = 0 := by
  have hA := harmonicWaveX_differentiable 𝓕 k E₀ φ
  rw [standingWaveX_def,
    magneticFieldMatrix_add hA (normalX.imagePotential_differentiable hA), Pi.add_apply,
    Pi.add_apply, Pi.add_apply, normalX_magneticFieldMatrix_imagePotential_succ_succ hA,
    harmonicWaveX_magneticFieldMatrix_succ_succ, harmonicWaveX_magneticFieldMatrix_succ_succ,
    neg_zero, add_zero]

/-- The entry `(0, i.succ)` of the magnetic field matrix of the standing wave, pairing the normal
of the mirror with its `i`-th direction along the mirror, is
`-2 * E₀ i / 𝓕.c * cos (k * 𝓕.c * t.val + φ i) * cos (k * x 0)`.
Here `k` is the wave number, and `E₀ i` and `φ i` are the amplitude and phase of the `i`-th
component of the incident electric field along the mirror. `𝓕.c` is the speed of light, `t.val`
is the time `t` as a real number, and `x 0` is the `x`-coordinate of the point `x`. Like the
electric field, it is a function of time times a function of position, with cosines in place of
sines. -/
lemma standingWaveX_magneticFieldMatrix_zero_succ (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) (i : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (0, i.succ) =
      -2 * E₀ i / 𝓕.c * Real.cos (k * 𝓕.c * t.val + φ i) * Real.cos (k * x 0) := by
  have hA := harmonicWaveX_differentiable 𝓕 k E₀ φ
  rw [standingWaveX_def,
    magneticFieldMatrix_add hA (normalX.imagePotential_differentiable hA), Pi.add_apply,
    Pi.add_apply, Pi.add_apply, normalX_magneticFieldMatrix_imagePotential_zero_succ hA,
    harmonicWaveX_magneticFieldMatrix_zero_succ _ _ hk,
    harmonicWaveX_magneticFieldMatrix_zero_succ _ _ hk, normalX_reflect_apply_zero]
  have h₁ := Real.cos_sub (k * 𝓕.c * t.val + φ i) (k * x 0)
  have h₂ := Real.cos_add (k * 𝓕.c * t.val + φ i) (k * x 0)
  rw [show k * 𝓕.c * t.val + φ i - k * x 0 = 𝓕.c * k * t.val - k * x 0 + φ i by ring] at h₁
  rw [show k * 𝓕.c * t.val + φ i + k * x 0 = 𝓕.c * k * t.val - k * -x 0 + φ i by ring] at h₂
  rw [h₁, h₂]
  ring

/-- On the nodes of the electric field, the planes `k * x 0 = m * π` for integers `m`, the
magnetic field has its antinodes. There the entry `(0, i.succ)` of the magnetic field matrix is
`(-1) ^ m * (-2 * E₀ i / 𝓕.c * cos (k * 𝓕.c * t.val + φ i))`. This is the largest amplitude the
standing wave reaches, twice that of the incident magnetic field. The mirror itself is the node
with `m = 0`. Here `k` is the wave number, and `E₀ i` and `φ i` are the amplitude and phase of
the `i`-th component of the incident electric field along the mirror. `𝓕.c` is the speed of
light, `t.val` is the time `t` as a real number, and `x 0` is the `x`-coordinate of the point
`x`. -/
lemma standingWaveX_magneticFieldMatrix_zero_succ_of_mul_eq_int_mul_pi (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ} (hx : k * x 0 = m * Real.pi)
    (t : Time) (i : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (0, i.succ) =
      (-1) ^ m * (-2 * E₀ i / 𝓕.c * Real.cos (k * 𝓕.c * t.val + φ i)) := by
  rw [standingWaveX_magneticFieldMatrix_zero_succ _ hk, hx, Real.cos_int_mul_pi]
  ring

end PlaneMirror

end Electromagnetism
