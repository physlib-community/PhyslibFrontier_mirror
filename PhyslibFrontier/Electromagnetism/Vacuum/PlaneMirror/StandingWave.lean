/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.HarmonicWave
public import PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity
public import PhyslibFrontier.Electromagnetism.Dynamics.PoyntingVector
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

The energy density of the standing wave, `ElectromagneticPotential.energyDensity`, has an
electric part from the sines and a magnetic part from the cosines. On the nodes of the electric
field all the energy is magnetic. Halfway between them all of it is electric. In time, the
energy moves back and forth between the two parts. A quarter of a period later, the time factors
`sin ^ 2` and `cos ^ 2` have traded places. So the energy densities at the two times add up to
`2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2`, the same at every point. Here `𝓕.ε₀` is the permittivity of free
space. Finally, we check that these formulas for the energy density are dimensionally correct.

The flow of energy is given by the Poynting vector, `ElectromagneticPotential.poyntingVector`.
For the standing wave it points along the `x`-axis. Its component `0` is
`𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 * sin (2 * (k * 𝓕.c * t.val + φ i)) * sin (2 * (k * x 0))`. It
vanishes at all times on the nodes of the electric field and on the nodes of the magnetic field.
So the energy only moves back and forth between neighbouring nodal planes, a quarter wavelength
apart. A quarter of a period later the energy flow has the opposite sign. So the standing wave
carries no energy on average, unlike the incident wave alone. We check that the formula for the
energy flow is dimensionally correct too.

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
- `PlaneMirror.standingWaveXEnergyDensityEq_isDimensionallyCorrect`,
  `PlaneMirror.standingWaveXNodalPlaneEnergyDensityEq_isDimensionallyCorrect`,
  `PlaneMirror.standingWaveXQuarterPeriodEq_isDimensionallyCorrect` and
  `PlaneMirror.standingWaveXEnergyDensityAddEq_isDimensionallyCorrect` : the formulas for the
  energy density are dimensionally correct.
- `PlaneMirror.standingWaveX_poyntingVector_succ` and
  `PlaneMirror.standingWaveX_poyntingVector_zero` : the Poynting vector of the standing wave
  points along the `x`-axis, and its component along that axis.
- `PlaneMirror.standingWaveX_poyntingVector_eq_zero_of_mul_eq_int_mul_pi_div_two` : no energy
  flows across the nodal planes of the electric and the magnetic field.
- `PlaneMirror.standingWaveX_poyntingVector_add_poyntingVector_vadd` : the Poynting vectors a
  quarter period apart add up to zero.
- `PlaneMirror.standingWaveXPoyntingVectorEq_isDimensionallyCorrect` : the formula for the energy
  flow is dimensionally correct.

## iii. Table of contents

- A. The standing wave
- B. Maxwell's equations and the boundary condition
- C. The electric field of the standing wave
- D. The nodes of the electric field
- E. The magnetic field of the standing wave
- F. The energy density of the standing wave
- G. Dimensional correctness of the energy density
- H. The energy flow of the standing wave
- I. Dimensional correctness of the energy flow

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 2.1 (the method of images),
  section 6.7 (the energy density and the Poynting vector), section 8.1 (fields at the
  surface of a perfect conductor) and section 8.7 (resonant cavities: standing waves between
  two conducting end faces, with `k d = p π` for end faces a distance `d` apart).
  [ref: jackson1999classical]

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

/-- The sum of the squares of all entries of the magnetic field matrix of the standing wave is
twice the sum of the squares of its entries `(0, i.succ)`. The entries `(i.succ, j.succ)`, which
pair two directions along the mirror, are zero. The matrix is antisymmetric, so each entry
`(i.succ, 0)` is minus the entry `(0, i.succ)`. Here `k` is the wave number, and `E₀` and `φ`
give the amplitudes and phases of the incident electric field. `𝓕.c` is the speed of light. `t`
is the time, and `x` the point. -/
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

/-- The energy density of the standing wave. Its electric part comes from the factor
`sin (k * 𝓕.c * t.val + φ i) * sin (k * x 0)` of the electric field, and its magnetic part from
the factor `cos (k * 𝓕.c * t.val + φ i) * cos (k * x 0)` of the magnetic field. Here `k` is the
wave number, and `E₀ i` and `φ i` are the amplitude and phase of the `i`-th component of the
incident electric field along the mirror. `𝓕.ε₀` is the permittivity of free space, and `𝓕.c`
the speed of light. `t.val` is the time `t` as a real number. `x 0` is the `x`-coordinate of the
point `x`. -/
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

/-- On the nodes of the electric field, the planes `k * x 0 = m * π` for integers `m`, all the
energy of the standing wave is magnetic. There the energy density is
`2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 * cos (k * 𝓕.c * t.val + φ i) ^ 2`. The mirror itself is the node with
`m = 0`. Here `k` is the wave number, and `E₀ i` and `φ i` are the amplitude and phase of the
`i`-th component of the incident electric field along the mirror. `𝓕.ε₀` is the permittivity
of free space, and `𝓕.c` the speed of light. `t.val` is the time `t` as a real number. `x 0` is
the `x`-coordinate of the point `x`. -/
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

/-- Halfway between the nodes of the electric field, on the planes
`k * x 0 = (2 * m + 1) * π / 2` for integers `m`, all the energy of the standing wave is
electric. These are the nodes of the magnetic field. There the energy density is
`2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 * sin (k * 𝓕.c * t.val + φ i) ^ 2`. Here `k` is the wave number, and
`E₀ i` and `φ i` are the amplitude and phase of the `i`-th component of the incident electric
field along the mirror. `𝓕.ε₀` is the permittivity of free space, and `𝓕.c` the speed of light.
`t.val` is the time `t` as a real number. `x 0` is the `x`-coordinate of the point `x`. -/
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

/-- The energy densities of the standing wave at two times a quarter period apart add up to
`2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2`, the same at every point. The quarter period is
`π / (2 * k * 𝓕.c)`, and `π / (2 * k * 𝓕.c) +ᵥ t` is the time that much after `t`. This shift
turns `sin (k * 𝓕.c * t.val + φ i)` into `cos (k * 𝓕.c * t.val + φ i)`, and the cosine into minus
the sine. So in the sum of the two energy densities, `sin ^ 2 + cos ^ 2 = 1` applies both in time
and in space. Here `k` is the wave number, and `E₀ i` and `φ i` are the amplitude and phase of
the `i`-th component of the incident electric field along the mirror. `𝓕.ε₀` is the
permittivity of free space, and `𝓕.c` the speed of light. `t.val` is the time `t` as a real
number. -/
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

## G. Dimensional correctness of the energy density

We state the formulas of section F on quantities that carry their SI dimensions, and show that
they are dimensionally correct. The dimensions are built from mass `M𝓭`, length `L𝓭`, time
`T𝓭` and charge `C𝓭`. This follows `ElectromagneticPotential.EnergyDensityEq`, which does the
same for the definition of the energy density. As there, the relations are stated on `WithDim`
values, because Physlib has no `CarriesDimension` instances for `FreeSpace` or
`ElectromagneticPotential`.

In the relations, `k` is the wave number, `c` the speed of light and `t` the time. `x` is the
`x`-coordinate of the point. `φ i` is the phase of the `i`-th component of the incident
electric field along the mirror. The phases of the sines and cosines are `k * c * t + φ i` and
`k * x`. The products `k * c * t` and `k * x` are dimensionless, and `φ i` is a plain number.
So a change of units leaves the phases unchanged. In the proofs, Physlib's
`WithDim.scaleUnit_dim_eq_zero` shows this for the two products.

-/

open Dimension

/-- The closed form of the energy density of the standing wave, from
`standingWaveX_energyDensity`, stated on quantities that carry their SI dimensions. Here `u` is
an energy per unit volume, and `ε₀` a permittivity. `E₀` gives the amplitudes of the incident
electric field, and `φ` its phases, which are dimensionless. `k` is a wave number, an inverse
length. `c` is a speed, and `t` a time. `x` is the `x`-coordinate of a point, a length. The
relation is needed to state that the closed form is dimensionally correct, in
`standingWaveXEnergyDensityEq_isDimensionallyCorrect`. It is stated on `WithDim` values for the
reason given at the start of this section. -/
def StandingWaveXEnergyDensityEq (u : WithDim (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (ε₀ : WithDim (C𝓭 * C𝓭 * T𝓭 * T𝓭 * M𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (E₀ : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (Fin d → ℝ)) (k : WithDim L𝓭⁻¹ ℝ)
    (c : WithDim (L𝓭 * T𝓭⁻¹) ℝ) (t : WithDim T𝓭 ℝ) (x : WithDim L𝓭 ℝ) (φ : Fin d → ℝ) :
    Prop :=
  u.val = 2 * ε₀.val * ∑ i, E₀.val i ^ 2 *
    (Real.sin (k.val * c.val * t.val + φ i) ^ 2 * Real.sin (k.val * x.val) ^ 2 +
      Real.cos (k.val * c.val * t.val + φ i) ^ 2 * Real.cos (k.val * x.val) ^ 2)

/-- The energy density of the standing wave satisfies the relation
`StandingWaveXEnergyDensityEq`. Here `k` is the wave number, and `E₀ i` and `φ i` are the
amplitude and phase of the `i`-th component of the incident electric field along the mirror.
The constants are the permittivity `𝓕.ε₀` and the speed of light `𝓕.c`. The time is `t.val`,
the time `t` as a real number. The length is `x 0`, the `x`-coordinate of the point `x`. -/
lemma standingWaveXEnergyDensityEq_energyDensity (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    StandingWaveXEnergyDensityEq ⟨(standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x⟩ ⟨𝓕.ε₀⟩ ⟨E₀⟩
      ⟨k⟩ ⟨𝓕.c⟩ ⟨t.val⟩ ⟨x 0⟩ φ :=
  standingWaveX_energyDensity 𝓕 hk E₀ φ t x

/-- The closed form of the energy density of the standing wave is dimensionally correct. The
relation `StandingWaveXEnergyDensityEq` holds in one system of units if and only if it holds in
every system of units. The proof uses that the phases of the sines and cosines are
dimensionless. -/
lemma standingWaveXEnergyDensityEq_isDimensionallyCorrect :
    IsDimensionallyCorrect (StandingWaveXEnergyDensityEq (d := d)) := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, StandingWaveXEnergyDensityEq, eq_iff_iff,
    WithDim.val_mul_eq_mul, DMul.hMul_scaleUnit]
  intro u1 u2 u ε₀ E₀ k c t x φ
  simp only [WithDim.scaleUnit_dim_eq_zero (k * c * t) u2 u1,
    WithDim.scaleUnit_dim_eq_zero (k * x) u2 u1]
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    Pi.smul_apply, NNReal.coe_mul, NNReal.coe_inv, mul_pow,
    mul_assoc (_ ^ 2 * _ ^ 2 * _ ^ 2 * _ ^ 2 * _ ^ 2), ← Finset.mul_sum]
  rw [mul_comm _ u.val, ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  rw [div_eq_iff (by simp)]
  field_simp
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

/-- The relation `u = 2 * ε₀ * ∑ i, E₀ i ^ 2 * f (k * c * t + φ i) ^ 2` for the energy density
of the standing wave on its nodal planes, stated on quantities that carry their SI dimensions.
On the nodal planes of the electric field the energy is all magnetic, and `f` is `Real.cos`. On
the nodal planes of the magnetic field, halfway between them, the energy is all electric, and `f`
is `Real.sin`. Here `u` is an energy per unit volume, and `ε₀` a permittivity. `E₀` gives the
amplitudes of the incident electric field, and `φ` its phases, which are dimensionless. `k` is a
wave number, an inverse length. `c` is a speed, and `t` a time. The relation is needed to state
that these formulas are dimensionally correct, in
`standingWaveXNodalPlaneEnergyDensityEq_isDimensionallyCorrect`. It is stated on `WithDim` values
for the reason given at the start of this section. -/
def StandingWaveXNodalPlaneEnergyDensityEq (u : WithDim (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (ε₀ : WithDim (C𝓭 * C𝓭 * T𝓭 * T𝓭 * M𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (E₀ : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (Fin d → ℝ)) (k : WithDim L𝓭⁻¹ ℝ)
    (c : WithDim (L𝓭 * T𝓭⁻¹) ℝ) (t : WithDim T𝓭 ℝ) (f : ℝ → ℝ) (φ : Fin d → ℝ) : Prop :=
  u.val = 2 * ε₀.val * ∑ i, E₀.val i ^ 2 * f (k.val * c.val * t.val + φ i) ^ 2

/-- On the nodes of the electric field, the planes `k * x 0 = m * π` for integers `m`, the
energy density of the standing wave satisfies the relation
`StandingWaveXNodalPlaneEnergyDensityEq` with `Real.cos`. This is
`standingWaveX_energyDensity_of_mul_eq_int_mul_pi`. Here `k` is the wave number, and `x 0` is the
`x`-coordinate of the point `x`. `E₀ i` and `φ i` are the amplitude and phase of the `i`-th
component of the incident electric field along the mirror. The constants are the permittivity
`𝓕.ε₀` and the speed of light `𝓕.c`, and `t.val` is the time `t` as a real number. -/
lemma standingWaveXNodalPlaneEnergyDensityEq_cos_of_mul_eq_int_mul_pi (𝓕 : FreeSpace) {k : ℝ}
    (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ} (hx : k * x 0 = m * Real.pi)
    (t : Time) :
    StandingWaveXNodalPlaneEnergyDensityEq ⟨(standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x⟩
      ⟨𝓕.ε₀⟩ ⟨E₀⟩ ⟨k⟩ ⟨𝓕.c⟩ ⟨t.val⟩ Real.cos φ :=
  standingWaveX_energyDensity_of_mul_eq_int_mul_pi 𝓕 hk E₀ φ hx t

/-- Halfway between the nodes of the electric field, on the planes
`k * x 0 = (2 * m + 1) * π / 2` for integers `m`, the energy density of the standing wave
satisfies the relation `StandingWaveXNodalPlaneEnergyDensityEq` with `Real.sin`. These planes are
the nodes of the magnetic field. This is
`standingWaveX_energyDensity_of_mul_eq_odd_mul_pi_div_two`. Here `k` is the wave number, and
`x 0` is the `x`-coordinate of the point `x`. `E₀ i` and `φ i` are the amplitude and phase of the
`i`-th component of the incident electric field along the mirror. The constants are the
permittivity `𝓕.ε₀` and the speed of light `𝓕.c`, and `t.val` is the time `t` as a real
number. -/
lemma standingWaveXNodalPlaneEnergyDensityEq_sin_of_mul_eq_odd_mul_pi_div_two (𝓕 : FreeSpace)
    {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) {x : Space d.succ} {m : ℤ}
    (hx : k * x 0 = (2 * m + 1) * Real.pi / 2) (t : Time) :
    StandingWaveXNodalPlaneEnergyDensityEq ⟨(standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x⟩
      ⟨𝓕.ε₀⟩ ⟨E₀⟩ ⟨k⟩ ⟨𝓕.c⟩ ⟨t.val⟩ Real.sin φ :=
  standingWaveX_energyDensity_of_mul_eq_odd_mul_pi_div_two 𝓕 hk E₀ φ hx t

/-- The energy density of the standing wave on its nodal planes is dimensionally correct. The
relation `StandingWaveXNodalPlaneEnergyDensityEq` holds in one system of units if and only if it
holds in every system of units. -/
lemma standingWaveXNodalPlaneEnergyDensityEq_isDimensionallyCorrect :
    IsDimensionallyCorrect (StandingWaveXNodalPlaneEnergyDensityEq (d := d)) := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, StandingWaveXNodalPlaneEnergyDensityEq, eq_iff_iff,
    WithDim.val_mul_eq_mul, DMul.hMul_scaleUnit]
  intro u1 u2 u ε₀ E₀ k c t f φ
  simp only [WithDim.scaleUnit_dim_eq_zero (k * c * t) u2 u1]
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    Pi.smul_apply, NNReal.coe_mul, NNReal.coe_inv, mul_pow,
    mul_assoc (_ ^ 2 * _ ^ 2 * _ ^ 2 * _ ^ 2 * _ ^ 2), ← Finset.mul_sum]
  rw [mul_comm _ u.val, ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  rw [div_eq_iff (by simp)]
  field_simp

/-- The relation `τ = π / (2 * k * c)` for a quarter of the period of the standing wave, stated
on quantities that carry their SI dimensions. Here `τ` is a time. `k` is a wave number, an
inverse length. `c` is a speed. The relation is needed to state that the quarter period is a
time, in `standingWaveXQuarterPeriodEq_isDimensionallyCorrect`. It is stated on `WithDim` values
for the reason given at the start of this section. -/
def StandingWaveXQuarterPeriodEq (τ : WithDim T𝓭 ℝ) (k : WithDim L𝓭⁻¹ ℝ)
    (c : WithDim (L𝓭 * T𝓭⁻¹) ℝ) : Prop :=
  τ.val = Real.pi / (2 * k.val * c.val)

/-- The time shift `π / (2 * k * 𝓕.c)` in `standingWaveX_energyDensity_add_energyDensity_vadd`
satisfies the relation `StandingWaveXQuarterPeriodEq`. Here `k` is the wave number, and `𝓕.c` the
speed of light. -/
lemma standingWaveXQuarterPeriodEq_pi_div (𝓕 : FreeSpace) (k : ℝ) :
    StandingWaveXQuarterPeriodEq ⟨Real.pi / (2 * k * 𝓕.c)⟩ ⟨k⟩ ⟨𝓕.c⟩ := rfl

/-- The quarter period of the standing wave is dimensionally correct: `π / (2 * k * c)` is a
time. Here `k` is a wave number, an inverse length, and `c` a speed. The relation
`StandingWaveXQuarterPeriodEq` holds in one system of units if and only if it holds in every
system of units. -/
lemma standingWaveXQuarterPeriodEq_isDimensionallyCorrect :
    IsDimensionallyCorrect StandingWaveXQuarterPeriodEq := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, StandingWaveXQuarterPeriodEq, eq_iff_iff]
  intro u1 u2 τ k c
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    NNReal.coe_mul, NNReal.coe_inv]
  rw [mul_comm _ τ.val, ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  field_simp

/-- The relation `u₁ + u₂ = 2 * ε₀ * ∑ i, E₀ i ^ 2` for the energy densities of the standing
wave a quarter period apart, stated on quantities that carry their SI dimensions. Here `u₁` and
`u₂` are energies per unit volume, and `ε₀` a permittivity. `E₀` gives the amplitudes of the
incident electric field. The relation is needed to state that this sum is dimensionally correct,
in `standingWaveXEnergyDensityAddEq_isDimensionallyCorrect`. It is stated on `WithDim` values for
the reason given at the start of this section. -/
def StandingWaveXEnergyDensityAddEq (u₁ u₂ : WithDim (M𝓭 * L𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (ε₀ : WithDim (C𝓭 * C𝓭 * T𝓭 * T𝓭 * M𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (E₀ : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (Fin d → ℝ)) : Prop :=
  u₁.val + u₂.val = 2 * ε₀.val * ∑ i, E₀.val i ^ 2

/-- The energy densities of the standing wave at the times `t` and `π / (2 * k * 𝓕.c) +ᵥ t`
satisfy the relation `StandingWaveXEnergyDensityAddEq`. This is
`standingWaveX_energyDensity_add_energyDensity_vadd`. Here `t` is a time, and
`π / (2 * k * 𝓕.c) +ᵥ t` the time a quarter period later. `k` is the wave number, and `𝓕.c` the
speed of light. `E₀ i` and `φ i` are the amplitude and phase of the `i`-th component of the
incident electric field along the mirror. `𝓕.ε₀` is the permittivity of free space, and `x` the
point. -/
lemma standingWaveXEnergyDensityAddEq_energyDensity (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    StandingWaveXEnergyDensityAddEq ⟨(standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x⟩
      ⟨(standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 ((Real.pi / (2 * k * 𝓕.c)) +ᵥ t) x⟩ ⟨𝓕.ε₀⟩
      ⟨E₀⟩ :=
  standingWaveX_energyDensity_add_energyDensity_vadd 𝓕 hk E₀ φ t x

/-- The sum of the energy densities a quarter period apart is dimensionally correct. The
relation `StandingWaveXEnergyDensityAddEq` holds in one system of units if and only if it holds
in every system of units. -/
lemma standingWaveXEnergyDensityAddEq_isDimensionallyCorrect :
    IsDimensionallyCorrect (StandingWaveXEnergyDensityAddEq (d := d)) := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, StandingWaveXEnergyDensityAddEq, eq_iff_iff]
  intro u1 u2 u₁ u₂ ε₀ E₀
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    Pi.smul_apply, NNReal.coe_mul, NNReal.coe_inv, mul_pow, ← Finset.mul_sum, ← mul_add]
  rw [mul_comm _ (u₁.val + u₂.val), ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  rw [div_eq_iff (by simp)]
  field_simp

/-!

## H. The energy flow of the standing wave

-/

/-- The component `i.succ` of the Poynting vector of the standing wave, its `i`-th component
along the mirror, is zero. The energy of the standing wave flows only along the `x`-axis, normal
to the mirror. Here `k` is the wave number, and `E₀` and `φ` give the amplitudes and phases of
the incident electric field. `𝓕` is free space. `t` is the time, and `x` the point. -/
lemma standingWaveX_poyntingVector_succ (𝓕 : FreeSpace) (k : ℝ) (E₀ φ : Fin d → ℝ) (t : Time)
    (x : Space d.succ) (i : Fin d) :
    (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x i.succ = 0 := by
  simp [poyntingVector_apply, Fin.sum_univ_succ, standingWaveX_electricField_zero,
    standingWaveX_magneticFieldMatrix_succ_succ]

/-- The component `0` of the Poynting vector of the standing wave, along the `x`-axis, is
`𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 * sin (2 * (k * 𝓕.c * t.val + φ i)) * sin (2 * (k * x 0))`. It
comes from the electric field along the mirror and the entries `(0, i.succ)` of the magnetic
field matrix. The electric field is a product of two sines, and these entries a product of two
cosines. So their product has a sine times a cosine of the same angle, in time and in space. This
gives the sines of twice the angles. So the energy flow oscillates at twice the frequency of the
wave, and varies along `x` with half the wavelength. Here `k` is the wave number, and `E₀ i` and
`φ i` are the amplitude and phase of the `i`-th component of the incident electric field along
the mirror. `𝓕.ε₀` is the permittivity of free space, and `𝓕.c` the speed of light. `t.val` is
the time `t` as a real number. `x 0` is the `x`-coordinate of the point `x`. -/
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

/-- On the nodes of the electric field and on the nodes of the magnetic field, no energy flows.
These are the planes `k * x 0 = m * π / 2` for integers `m`. For even `m` they are the nodes of
the electric field, the mirror included. For odd `m` they are the nodes of the magnetic field,
halfway between. There the Poynting vector of the standing wave vanishes at all times. So the
energy of the standing wave stays between neighbouring nodal planes, a quarter wavelength apart.
Here `k` is the wave number, and `x 0` is the `x`-coordinate of the point `x`. `E₀` and `φ` give
the amplitudes and phases of the incident electric field. -/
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

/-- The Poynting vectors of the standing wave at two times a quarter period apart add up to zero,
at every point. The quarter period is `π / (2 * k * 𝓕.c)`, and `π / (2 * k * 𝓕.c) +ᵥ t` is the
time that much after `t`. The shift adds `π` to the phase `2 * (k * 𝓕.c * t.val + φ i)` of the
energy flow, which changes its sign. So the energy flowing one way in the first quarter period
flows back in the next, and the standing wave carries no energy on average. Here `k` is the wave
number, and `E₀` and `φ` give the amplitudes and phases of the incident electric field. `𝓕.c` is
the speed of light. `t.val` is the time `t` as a real number, and `x` the point. -/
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

/-!

## I. Dimensional correctness of the energy flow

We state the closed form of the energy flow from section H on quantities that carry their SI
dimensions, as in section G. The other results of section H say that the Poynting vector, or a
sum of two Poynting vectors, is zero. A zero right-hand side holds in every system of units, so
they need no such relation.

-/

/-- The closed form of the component `0` of the Poynting vector of the standing wave, from
`standingWaveX_poyntingVector_zero`, stated on quantities that carry their SI dimensions. Here
`S` is an energy per unit area per unit time, and `ε₀` a permittivity. `E₀` gives the amplitudes
of the incident electric field, and `φ` its phases, which are dimensionless. `k` is a wave number,
an inverse length. `c` is a speed, and `t` a time. `x` is the `x`-coordinate of a point, a length.
The relation is needed to state that the closed form is dimensionally correct, in
`standingWaveXPoyntingVectorEq_isDimensionallyCorrect`. It is stated on `WithDim` values for the
reason given at the start of section G. -/
def StandingWaveXPoyntingVectorEq (S : WithDim (M𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * T𝓭⁻¹) ℝ)
    (ε₀ : WithDim (C𝓭 * C𝓭 * T𝓭 * T𝓭 * M𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹ * L𝓭⁻¹) ℝ)
    (E₀ : WithDim (M𝓭 * L𝓭 * T𝓭⁻¹ * T𝓭⁻¹ * C𝓭⁻¹) (Fin d → ℝ)) (k : WithDim L𝓭⁻¹ ℝ)
    (c : WithDim (L𝓭 * T𝓭⁻¹) ℝ) (t : WithDim T𝓭 ℝ) (x : WithDim L𝓭 ℝ) (φ : Fin d → ℝ) :
    Prop :=
  S.val = ε₀.val * c.val * ∑ i, E₀.val i ^ 2 *
    Real.sin (2 * (k.val * c.val * t.val + φ i)) * Real.sin (2 * (k.val * x.val))

/-- The component `0` of the Poynting vector of the standing wave satisfies the relation
`StandingWaveXPoyntingVectorEq`. Here `k` is the wave number, and `E₀ i` and `φ i` are the
amplitude and phase of the `i`-th component of the incident electric field along the mirror.
The constants are the permittivity `𝓕.ε₀` and the speed of light `𝓕.c`. The time is `t.val`,
the time `t` as a real number. The length is `x 0`, the `x`-coordinate of the point `x`. -/
lemma standingWaveXPoyntingVectorEq_poyntingVector (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    StandingWaveXPoyntingVectorEq ⟨(standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t x 0⟩ ⟨𝓕.ε₀⟩
      ⟨E₀⟩ ⟨k⟩ ⟨𝓕.c⟩ ⟨t.val⟩ ⟨x 0⟩ φ :=
  standingWaveX_poyntingVector_zero 𝓕 hk E₀ φ t x

/-- The closed form of the energy flow of the standing wave is dimensionally correct. The
relation `StandingWaveXPoyntingVectorEq` holds in one system of units if and only if it holds in
every system of units. The proof uses that the phases of the sines are dimensionless. -/
lemma standingWaveXPoyntingVectorEq_isDimensionallyCorrect :
    IsDimensionallyCorrect (StandingWaveXPoyntingVectorEq (d := d)) := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, StandingWaveXPoyntingVectorEq, eq_iff_iff,
    WithDim.val_mul_eq_mul, DMul.hMul_scaleUnit]
  intro u1 u2 S ε₀ E₀ k c t x φ
  simp only [WithDim.scaleUnit_dim_eq_zero (k * c * t) u2 u1,
    WithDim.scaleUnit_dim_eq_zero (k * x) u2 u1]
  simp only [WithDim.scaleUnit_val, map_mul, map_inv, NNReal.smul_def, smul_eq_mul,
    Pi.smul_apply, NNReal.coe_mul, NNReal.coe_inv, mul_pow,
    mul_assoc (_ ^ 2 * _ ^ 2 * _ ^ 2 * _ ^ 2 * _ ^ 2), ← Finset.mul_sum]
  rw [mul_comm _ S.val, ← eq_div_iff (by simp)]
  apply Iff.of_eq
  congr 1
  rw [div_eq_iff (by simp)]
  field_simp
  exact congrArg _ (Finset.sum_congr rfl fun i _ => by ring)

end PlaneMirror

end Electromagnetism
