/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.IsPlaneWave
/-!

# Plane waves in vacuum are transverse

## i. Overview

Physlib's `ElectromagneticPotential.IsPlaneWave` says that the electric and magnetic fields of a
potential depend on time and position only through the phase `⟪x, s.unit⟫_ℝ - 𝓕.c * t`. Here
`x` is the point, `t` the time, `s` the direction of travel and `𝓕.c` the speed of light.

In vacuum, Maxwell's equations make a plane wave transverse, up to a static field. Physlib's
`IsPlaneWave.electricField_eq_propogator_cross_magneticFieldMatrix` writes the electric field as
`𝓕.c` times the magnetic field matrix applied to `s.unit`, plus a constant. The magnetic field
matrix is antisymmetric, so the first term has no component along `s.unit`. So the component of
the electric field along the direction of travel is the same at all times and places. It is a
uniform static field, not part of the wave. In particular, if this component vanishes at one
phase, it vanishes at every phase, and the wave is transverse.

Likewise, Physlib's `IsPlaneWave.magneticFieldMatrix_eq_propogator_cross_electricField` fixes
the magnetic field of a plane wave by its electric field, up to a constant. So two plane waves
in the same direction with the same electric field have the same magnetic field, up to a static
field.

We need these for the reflection of plane waves by a mirror, in
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.SatisfiesBoundaryCondition` and
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ImagePotential`. There they let us replace
the assumption that the waves are transverse by Maxwell's equations.

## ii. Key results

- `ElectromagneticPotential.IsPlaneWave.inner_electricField_eq` : the component of the electric
  field along the direction of travel is the same at all times and places.
- `ElectromagneticPotential.IsPlaneWave.inner_electricFunction_eq_zero` : a plane wave whose
  electric field has no component along the direction of travel at one phase is transverse.
- `ElectromagneticPotential.IsPlaneWave.magneticFieldMatrix_eq_add_const_of_electricField_eq` :
  plane waves in the same direction with the same electric field have the same magnetic field,
  up to a static field.

## iii. Table of contents

- A. The longitudinal electric field of a plane wave
- B. The magnetic field of a plane wave

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 7.1 (plane waves in a
  nonconducting medium are transverse). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space
open scoped InnerProductSpace ContDiff

namespace ElectromagneticPotential

namespace IsPlaneWave

variable {d : ℕ} {𝓕 : FreeSpace} {A : ElectromagneticPotential d} {s : Direction d}

/-!

## A. The longitudinal electric field of a plane wave

-/

/-- For a plane wave solving Maxwell's equations in vacuum, the component of the electric field
along the direction of travel is the same at all times and places. Here `A` is the
electromagnetic potential, a plane wave travelling in the direction `s`. `A.electricField 𝓕.c` is
its electric field, and `𝓕.c` the speed of light. `t` and `t'` are two times, and `x` and `x'`
two points. -/
lemma inner_electricField_eq (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A)
    (h : IsExtrema 𝓕 A 0) (t t' : Time) (x x' : Space d) :
    ⟪A.electricField 𝓕.c t x, basis.repr s.unit⟫_ℝ =
      ⟪A.electricField 𝓕.c t' x', basis.repr s.unit⟫_ℝ := by
  choose C hC using P.electricField_eq_propogator_cross_magneticFieldMatrix hA h
  suffices hE : ∀ t x, ⟪A.electricField 𝓕.c t x, basis.repr s.unit⟫_ℝ = ∑ i, s.unit i * C i by
    rw [hE, hE]
  intro t x
  have hB : ∑ i, ∑ j, s.unit i * (𝓕.c * (A.magneticFieldMatrix 𝓕.c t x (i, j) * s.unit j)) =
      -∑ i, ∑ j, s.unit i * (𝓕.c * (A.magneticFieldMatrix 𝓕.c t x (i, j) * s.unit j)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      rw [A.magneticFieldMatrix_antisymm t x j i]
      ring
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, basis_repr_apply, hC _ t x,
    mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  linear_combination hB / 2

/-- For a plane wave solving Maxwell's equations in vacuum, the component of the electric field
along the direction of travel is the same at every phase. Here `A` is the electromagnetic
potential, a plane wave travelling in the direction `s`. `P.electricFunction` gives its electric
field as a function of the phase. `u` and `u'` are two phases. -/
lemma inner_electricFunction_eq (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A)
    (h : IsExtrema 𝓕 A 0) (u u' : ℝ) :
    ⟪P.electricFunction u, basis.repr s.unit⟫_ℝ =
      ⟪P.electricFunction u', basis.repr s.unit⟫_ℝ := by
  rw [P.electricFunction_eq_electricField]
  exact P.inner_electricField_eq hA h _ _ 0 0

/-- A plane wave solving Maxwell's equations in vacuum is transverse if it is transverse at one
phase. Here `A` is the electromagnetic potential, a plane wave travelling in the direction `s`.
`P.electricFunction` gives its electric field as a function of the phase. If the electric field
has no component along `s` at the phase `u₀`, it has none at any phase `u`. For example, this
holds for a pulse with no field ahead of it. -/
lemma inner_electricFunction_eq_zero (P : IsPlaneWave 𝓕 A s) (hA : ContDiff ℝ ∞ A)
    (h : IsExtrema 𝓕 A 0) {u₀ : ℝ} (h₀ : ⟪P.electricFunction u₀, basis.repr s.unit⟫_ℝ = 0)
    (u : ℝ) : ⟪P.electricFunction u, basis.repr s.unit⟫_ℝ = 0 := by
  rw [← h₀]
  exact P.inner_electricFunction_eq hA h u u₀

/-!

## B. The magnetic field of a plane wave

-/

/-- Two plane waves travelling in the same direction with the same electric field have the same
magnetic field, up to a static field. Here `A` and `A'` are the electromagnetic potentials,
plane waves travelling in the direction `s`. `A.electricField 𝓕.c` is the electric field of `A`,
and `𝓕.c` the speed of light. Then the magnetic field matrix of `A'` is that of `A` plus a
constant matrix `B₀`, at every time `t` and point `x`. -/
lemma magneticFieldMatrix_eq_add_const_of_electricField_eq {A' : ElectromagneticPotential d}
    (P : IsPlaneWave 𝓕 A s) (P' : IsPlaneWave 𝓕 A' s) (hA : ContDiff ℝ 2 A)
    (hA' : ContDiff ℝ 2 A') (hE : A'.electricField 𝓕.c = A.electricField 𝓕.c) :
    ∃ B₀ : Fin d × Fin d → ℝ, ∀ t x,
      A'.magneticFieldMatrix 𝓕.c t x = A.magneticFieldMatrix 𝓕.c t x + B₀ := by
  choose C hC using P.magneticFieldMatrix_eq_propogator_cross_electricField hA
  choose C' hC' using P'.magneticFieldMatrix_eq_propogator_cross_electricField hA'
  refine ⟨fun ij => C' ij.1 ij.2 - C ij.1 ij.2, fun t x => funext fun ij => ?_⟩
  rw [Pi.add_apply, hC' ij.1 ij.2 t x, hC ij.1 ij.2 t x, hE]
  ring

end IsPlaneWave

end ElectromagneticPotential

end Electromagnetism
