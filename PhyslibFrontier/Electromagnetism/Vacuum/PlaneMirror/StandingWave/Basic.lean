/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity
public import PhyslibFrontier.Electromagnetism.Dynamics.PoyntingVector
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.Vacuum.HarmonicWaveX.PoyntingVector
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
is `2 * E₀ i * sin (k * 𝓕.c * t.val + φ i) * sin (k * x 0)`. It is a function of time times a
function of position. So the electric field vanishes at all times on the planes
`k * x 0 = m * π`, for integers `m`. These are the nodal planes of the electric field, the nodes
of the standing wave. They lie half a wavelength apart, and the mirror is one of them. When the
incident field is not zero, these are the only planes on which the electric field vanishes at all
times.

A second mirror can only be placed where the electric field vanishes at all times. So a second
mirror a distance `L` in front of the first, on the plane `x 0 = -L`, is possible exactly when
`k * L = m * π` for an integer `m`. This is the same as the node condition at `x 0 = -L`, since
`-m` is an integer when `m` is. It is the condition for the modes of a cavity made of two
parallel mirrors, see `PlaneParallelCavity.standingWaveX_satisfiesBoundaryCondition_iff`.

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

The energy density of the standing wave, `ElectromagneticPotential.energyDensity`, has an
electric part from the sines and a magnetic part from the cosines. On the nodes of the electric
field, the planes `k * x 0 = m * π`, all the energy is magnetic. Halfway between them, on the
planes `k * x 0 = (2 * m + 1) * π / 2`, all of it is electric. These are the nodal planes of the
magnetic field. In time, the energy moves back and forth between the two parts. A quarter of a
period is `π / (2 * k * 𝓕.c)`. After it, the time factors `sin ^ 2` and `cos ^ 2` have traded
places. So the energy densities at the two times add up to `2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2`, the same
at every point. Here `𝓕.ε₀` is the permittivity of free space.

The flow of energy is given by the Poynting vector, `ElectromagneticPotential.poyntingVector`.
For the standing wave it points along the `x`-axis. Its component `0` is
`𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 * sin (2 * (k * 𝓕.c * t.val + φ i)) * sin (2 * (k * x 0))`. It
vanishes at all times on the nodes of the electric field and on the nodes of the magnetic field,
together the planes `k * x 0 = m * π / 2`. So the energy only moves back and forth between
neighbouring nodal planes, a quarter wavelength apart. A quarter of a period later the energy
flow has the opposite sign. So the standing wave carries no energy on average, unlike the
incident wave alone.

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
- `PlaneMirror.standingWaveX_energyDensity` : the energy density of the standing wave.
- `PlaneMirror.standingWaveX_energyDensity_of_mul_eq_int_mul_pi` and
  `PlaneMirror.standingWaveX_energyDensity_of_mul_eq_odd_mul_pi_div_two` : on the nodes of the
  electric field the energy is all magnetic. Halfway between them it is all electric.
- `PlaneMirror.standingWaveX_energyDensity_add_energyDensity_vadd` : the energy densities a
  quarter period apart add up to the same value at every point.
- `PlaneMirror.standingWaveX_poyntingVector_succ` and
  `PlaneMirror.standingWaveX_poyntingVector_zero` : the Poynting vector of the standing wave
  points along the `x`-axis, and its component along that axis.
- `PlaneMirror.standingWaveX_poyntingVector_eq_zero_of_mul_eq_int_mul_pi_div_two` : no energy
  flows across the nodal planes of the electric and the magnetic field.
- `PlaneMirror.standingWaveX_poyntingVector_add_poyntingVector_vadd` : the Poynting vectors a
  quarter period apart add up to zero.

## iii. Table of contents

- A. The standing wave
- B. Maxwell's equations and the boundary condition
- C. The electric field of the standing wave
- D. The nodes of the electric field
- E. The magnetic field of the standing wave
- F. The energy density of the standing wave
- G. The energy flow of the standing wave

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 2.1 (the method of images),
  section 6.7 (the energy density and the Poynting vector), section 8.1 (fields at the
  surface of a perfect conductor) and section 8.6 (Resonant Cavities: standing waves between
  two conducting end faces, with `k d = p π` for end faces a distance `d` apart).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open ElectromagneticPotential

namespace PlaneMirror

variable {d : ℕ}

/-!

## A. The standing wave

-/

/-- The standing wave in front of the plane mirror `PlaneMirror.normalX`, whose normal is along
the `x`-axis. It is Physlib's harmonic wave travelling along the `x`-axis, with wave number `k`,
amplitudes `E₀` and phases `φ`, plus its image in the mirror, the reflected wave. -/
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

open ContDiff in
lemma standingWaveX_contDiff (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) :
    ContDiff ℝ ∞ (standingWaveX 𝓕 k E₀ φ) := by
  rw [standingWaveX_def]
  have h := harmonicWaveX_contDiff ∞ 𝓕 k E₀ φ
  exact h.add (normalX.imagePotential_contDiff h)

/-- The electric field of the standing wave meets the boundary condition on the mirror. -/
lemma standingWaveX_satisfiesBoundaryCondition (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) :
    normalX.SatisfiesBoundaryCondition ((standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c) :=
  normalX.satisfiesBoundaryCondition_add_imagePotential (harmonicWaveX_differentiable 𝓕 k E₀ φ)

/-!

## C. The electric field of the standing wave

-/

/-- The electric field of the standing wave has no component along the `x`-axis, the direction
of travel of the incident and reflected waves. -/
lemma standingWaveX_electricField_zero (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) (t : Time)
    (x : Space d.succ) : (standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x 0 = 0 := by
  rw [standingWaveX_def,
    normalX.electricField_add_imagePotential (harmonicWaveX_differentiable 𝓕 k E₀ φ),
    PiLp.sub_apply, normalX_reflectField_apply_zero, harmonicWaveX_electricField_zero,
    harmonicWaveX_electricField_zero, neg_zero, sub_zero]

/-- Each component of the electric field of the standing wave along the mirror is a function of
time multiplied by a function of position. -/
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

/-- The electric field of the standing wave vanishes at all times on the planes a whole number
of half wavelengths from the mirror, its nodal planes. -/
lemma standingWaveX_electricField_eq_zero_of_mul_eq_int_mul_pi (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ} (hx : k * x 0 = m * Real.pi)
    (t : Time) :
    (standingWaveX 𝓕 k E₀ φ).electricField 𝓕.c t x = 0 := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [standingWaveX_electricField_zero, PiLp.zero_apply]
  · rw [standingWaveX_electricField_succ _ hk, hx, Real.sin_int_mul_pi, mul_zero,
      PiLp.zero_apply]

/-- When the incident wave is not zero, the electric field of the standing wave vanishes at all
times exactly on the planes a whole number of half wavelengths from the mirror. -/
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

/-- The entries of the magnetic field matrix of the standing wave which pair two directions
along the mirror are zero. In three dimensions the magnetic field therefore has no component
along the normal of the mirror, as at the surface of a perfect conductor. -/
lemma standingWaveX_magneticFieldMatrix_succ_succ (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) (i j : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (i.succ, j.succ) = 0 := by
  have hA := harmonicWaveX_differentiable 𝓕 k E₀ φ
  rw [standingWaveX_def,
    magneticFieldMatrix_add hA (normalX.imagePotential_differentiable hA), Pi.add_apply,
    Pi.add_apply, Pi.add_apply, normalX_magneticFieldMatrix_imagePotential_succ_succ hA,
    harmonicWaveX_magneticFieldMatrix_succ_succ, harmonicWaveX_magneticFieldMatrix_succ_succ,
    neg_zero, add_zero]

/-- Each entry of the magnetic field matrix of the standing wave which pairs the normal of the
mirror with a direction along the mirror is a function of time multiplied by a function of
position, with cosines where the electric field has sines. -/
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

/-- On the nodal planes of the electric field, the magnetic field of the standing wave has its
antinodes, with twice the amplitude of the incident magnetic field. -/
lemma standingWaveX_magneticFieldMatrix_zero_succ_of_mul_eq_int_mul_pi (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ} (hx : k * x 0 = m * Real.pi)
    (t : Time) (i : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (0, i.succ) =
      (-1) ^ m * (-2 * E₀ i / 𝓕.c * Real.cos (k * 𝓕.c * t.val + φ i)) := by
  rw [standingWaveX_magneticFieldMatrix_zero_succ _ hk, hx, Real.cos_int_mul_pi]
  ring

/-- The sum of the squares of all entries of the magnetic field matrix of the standing wave is
twice the sum of the squares of the entries which pair the normal of the mirror with a direction
along the mirror. -/
lemma standingWaveX_sum_magneticFieldMatrix_sq (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) :
    ∑ i, ∑ j, (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (i, j) ^ 2 =
      2 * ∑ i : Fin d, (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (0, i.succ) ^ 2 := by
  have hsym : ∀ i : Fin d,
      (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (i.succ, 0) ^ 2 =
        (standingWaveX 𝓕 k E₀ φ).magneticFieldMatrix 𝓕.c t x (0, i.succ) ^ 2 := fun i => by
    rw [magneticFieldMatrix_antisymm _ _ _ i.succ 0, neg_sq]
  simp only [Fin.sum_univ_succ, magneticFieldMatrix_diag_eq_zero,
    standingWaveX_magneticFieldMatrix_succ_succ, hsym, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, add_zero, zero_add]
  ring

/-!

## F. The energy density of the standing wave

-/

/-- The energy density of the standing wave is the sum of an electric part, with sines in time
and in position, and a magnetic part, with cosines in their place. -/
lemma standingWaveX_energyDensity (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ)
    (t : Time) (x : Space d.succ) :
    (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x = 2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 *
      (Real.sin (k * 𝓕.c * t.val + φ i) ^ 2 * Real.sin (k * x 0) ^ 2 +
        Real.cos (k * 𝓕.c * t.val + φ i) ^ 2 * Real.cos (k * x 0) ^ 2) := by
  have hc := 𝓕.c_sq
  have hcne : (𝓕.c : ℝ) ≠ 0 := 𝓕.c.val_ne_zero
  rw [energyDensity_def, standingWaveX_sum_magneticFieldMatrix_sq, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_succ]
  simp only [Real.norm_eq_abs, sq_abs, standingWaveX_electricField_zero,
    standingWaveX_electricField_succ _ hk, standingWaveX_magneticFieldMatrix_zero_succ _ hk,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  field_simp
  rw [hc]
  field_simp

/-- On the nodal planes of the electric field, all the energy of the standing wave is
magnetic. -/
lemma standingWaveX_energyDensity_of_mul_eq_int_mul_pi (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ} (hx : k * x 0 = m * Real.pi) (t : Time) :
    (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x =
      2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 * Real.cos (k * 𝓕.c * t.val + φ i) ^ 2 := by
  have hs := Real.sin_int_mul_pi m
  have hc := Real.cos_sq_add_sin_sq (m * Real.pi)
  rw [standingWaveX_energyDensity _ hk, hx]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hs] at hc ⊢
  linear_combination E₀ i ^ 2 * Real.cos (k * 𝓕.c * t.val + φ i) ^ 2 * hc

/-- Halfway between the nodal planes of the electric field, on the nodal planes of the magnetic
field, all the energy of the standing wave is electric. -/
lemma standingWaveX_energyDensity_of_mul_eq_odd_mul_pi_div_two (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ}
    (hx : k * x 0 = (2 * m + 1) * Real.pi / 2) (t : Time) :
    (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x =
      2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 * Real.sin (k * 𝓕.c * t.val + φ i) ^ 2 := by
  have hcos : Real.cos (k * x 0) = 0 := Real.cos_eq_zero_iff.mpr ⟨m, hx⟩
  have hc := Real.cos_sq_add_sin_sq (k * x 0)
  rw [standingWaveX_energyDensity _ hk]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [hcos] at hc ⊢
  linear_combination E₀ i ^ 2 * Real.sin (k * 𝓕.c * t.val + φ i) ^ 2 * hc

/-- The energy densities of the standing wave at two times a quarter period apart add up to the
same value at every point, so the energy moves back and forth between its electric and magnetic
parts. -/
lemma standingWaveX_energyDensity_add_energyDensity_vadd (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x +
      (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 ((Real.pi / (2 * k * 𝓕.c)) +ᵥ t) x =
      2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 := by
  have hkc : k * 𝓕.c.val ≠ 0 := mul_ne_zero hk 𝓕.c.val_ne_zero
  rw [standingWaveX_energyDensity _ hk, standingWaveX_energyDensity _ hk, ← mul_add,
    ← Finset.sum_add_distrib, Time.vadd_val]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hθ : k * 𝓕.c * (Real.pi / (2 * k * 𝓕.c) + t.val) + φ i =
      k * 𝓕.c * t.val + φ i + Real.pi / 2 := by
    field_simp
    ring
  have h₁ := Real.cos_sq_add_sin_sq (k * 𝓕.c * t.val + φ i)
  have h₂ := Real.cos_sq_add_sin_sq (k * x 0)
  rw [hθ, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two]
  linear_combination E₀ i ^ 2 * ((Real.cos (k * x 0) ^ 2 + Real.sin (k * x 0) ^ 2) * h₁ + h₂)

/-!

## G. The energy flow of the standing wave

-/

/-- The Poynting vector of the standing wave has no component along the mirror, so the energy
flows only along the normal of the mirror. -/
lemma standingWaveX_poyntingVector_succ (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) (t : Time)
    (x : Space d.succ) (i : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x i.succ = 0 := by
  simp [poyntingVector_apply, Fin.sum_univ_succ, standingWaveX_electricField_zero,
    standingWaveX_magneticFieldMatrix_succ_succ]

/-- The component of the Poynting vector of the standing wave along the normal of the mirror
oscillates at twice the frequency of the wave, and varies in space with half its wavelength. -/
lemma standingWaveX_poyntingVector_zero (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x 0 = 𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 *
      Real.sin (2 * (k * 𝓕.c * t.val + φ i)) * Real.sin (2 * (k * x 0)) := by
  have hc := 𝓕.c_sq
  have hcne : (𝓕.c : ℝ) ≠ 0 := 𝓕.c.val_ne_zero
  have hμ := 𝓕.μ₀_ne_zero
  rw [poyntingVector_apply, Fin.sum_univ_succ, magneticFieldMatrix_diag_eq_zero, mul_zero,
    zero_add, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [magneticFieldMatrix_antisymm _ _ _ i.succ 0, standingWaveX_electricField_succ _ hk,
    standingWaveX_magneticFieldMatrix_zero_succ _ hk, Real.sin_two_mul, Real.sin_two_mul]
  field_simp
  rw [hc]
  field_simp

/-- For the standing wave formed by reflecting a harmonic plane wave at normal incidence
from a plane mirror, the energy flux equals the incident flux at the observation point
minus the incident flux at its mirror image. -/
lemma standingWaveX_poyntingVector_eq_harmonicWaveX_poyntingVector_sub_poyntingVector_reflect
    (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x =
      (harmonicWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x -
      (harmonicWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t (normalX.reflect x) := by
  ext i
  rw [PiLp.sub_apply]
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [standingWaveX_poyntingVector_zero _ hk, harmonicWaveX_poyntingVector_zero _ hk,
      harmonicWaveX_poyntingVector_zero _ hk, harmonicWaveX_energyDensity _ hk,
      harmonicWaveX_energyDensity _ hk, normalX_reflect_apply_zero, ← mul_sub, ← mul_sub,
      ← Finset.sum_sub_distrib, ← mul_assoc 𝓕.c.val 𝓕.ε₀, mul_comm 𝓕.c.val]
    refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [show k * 𝓕.c * t.val - k * x 0 + φ i = k * 𝓕.c * t.val + φ i - k * x 0 by ring,
      show k * 𝓕.c * t.val - k * -x 0 + φ i = k * 𝓕.c * t.val + φ i + k * x 0 by ring,
      Real.cos_sub, Real.cos_add (_ + φ i) (k * x 0), Real.sin_two_mul, Real.sin_two_mul]
    ring
  · rw [standingWaveX_poyntingVector_succ, harmonicWaveX_poyntingVector_succ,
      harmonicWaveX_poyntingVector_succ, sub_zero]

/-- No energy flows across the nodal planes of the electric field or of the magnetic field of
the standing wave, so the energy stays between neighbouring nodal planes. -/
lemma standingWaveX_poyntingVector_eq_zero_of_mul_eq_int_mul_pi_div_two (𝓕 : FreeSpace)
    {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ}
    (hx : k * x 0 = m * Real.pi / 2) (t : Time) :
    (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x = 0 := by
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [standingWaveX_poyntingVector_zero _ hk, hx, mul_div_cancel₀ _ two_ne_zero,
      Real.sin_int_mul_pi, PiLp.zero_apply]
    simp
  · rw [standingWaveX_poyntingVector_succ, PiLp.zero_apply]

/-- The Poynting vectors of the standing wave at two times a quarter period apart add up to
zero, so the standing wave carries no energy on average. -/
lemma standingWaveX_poyntingVector_add_poyntingVector_vadd (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x +
      (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 ((Real.pi / (2 * k * 𝓕.c)) +ᵥ t) x = 0 := by
  have hkc : k * 𝓕.c.val ≠ 0 := mul_ne_zero hk 𝓕.c.val_ne_zero
  ext i
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
  · rw [PiLp.add_apply, standingWaveX_poyntingVector_zero _ hk,
      standingWaveX_poyntingVector_zero _ hk, PiLp.zero_apply, Time.vadd_val, ← mul_add,
      ← Finset.sum_add_distrib]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun i _ => ?_)
    have hθ : 2 * (k * 𝓕.c * (Real.pi / (2 * k * 𝓕.c) + t.val) + φ i) =
        2 * (k * 𝓕.c * t.val + φ i) + Real.pi := by
      field_simp
      ring
    rw [hθ, Real.sin_add_pi]
    ring
  · rw [PiLp.add_apply, standingWaveX_poyntingVector_succ, standingWaveX_poyntingVector_succ,
      add_zero, PiLp.zero_apply]

end PlaneMirror

end Electromagnetism
