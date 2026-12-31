/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ReflectedElectricFieldAt
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.SatisfiesBoundaryCondition.Basic
/-!

# Double reflection in a plane-parallel cavity

## i. Overview

An incident electric field that reproduces itself after reflection first in the mirror at
zero and then in the second mirror can be paired with its first image to satisfy both
boundary conditions. For oblique plane waves the profile shift involves the projection
of the mirror spacing onto the incident direction, not the ray path length.
This is a spatial comparison at fixed time, not a propagation time.

## ii. Key results

- `reflectedElectricFieldAt_reflectedPlaneWave` : the returning plane wave.
- `satisfiesBoundaryCondition_of_periodic` : a sufficient condition at arbitrary incidence.

## iii. Table of contents

- A. Closure under two reflections
- B. Plane waves at arbitrary incidence

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.1 (perfect conductor
  boundary conditions). [ref: jackson1999classical]

-/

@[expose] public section

open Space ClassicalMechanics
open scoped InnerProductSpace

namespace Electromagnetism.PlaneParallelCavity

variable {d : ℕ} (C : PlaneParallelCavity d)

/-!

## A. Closure under two reflections

-/

/-- An electric field reproduced by two successive reflections satisfies both cavity
boundary conditions when added to its first image. -/
lemma satisfiesBoundaryCondition_of_reflectedElectricFieldAt_eq_self
    {E : Time → Space d → EuclideanSpace ℝ (Fin d)}
    (h : C.mirror.reflectedElectricFieldAt (-C.length)
      (C.mirror.reflectedElectricFieldAt 0 E) = E) :
    C.SatisfiesBoundaryCondition (E + C.mirror.reflectedElectricFieldAt 0 E) := by
  constructor
  · intro t x hx v hv
    exact C.mirror.inner_add_reflectedElectricFieldAt_eq_zero E t
      (C.mirror.mem_plane_iff.mp hx) hv
  · intro t x hx v hv
    have he := C.mirror.inner_add_reflectedElectricFieldAt_eq_zero
      (C.mirror.reflectedElectricFieldAt 0 E) t (C.mem_secondPlane_iff.mp hx) hv
    rw [h, add_comm] at he
    exact he

/-!

## B. Plane waves at arbitrary incidence

-/

variable (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Direction d)

/-- Two cavity reflections shift a plane wave's profile argument by twice the projection
of the cavity length along its propagation direction. -/
lemma reflectedElectricFieldAt_reflectedPlaneWave :
    C.mirror.reflectedElectricFieldAt (-C.length) (C.mirror.reflectedPlaneWave E₀ c s) =
      planeWave (fun u => E₀ (u + 2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ)) c s := by
  rw [← C.mirror.reflectedElectricFieldAt_zero_planeWave]
  funext t x
  rw [C.mirror.reflectedElectricFieldAt_reflectedElectricFieldAt, zero_sub, neg_neg,
    planeWave_eq, planeWave_eq, inner_add_left, real_inner_smul_left,
    real_inner_comm C.mirror.normal.unit s.unit, add_sub_right_comm]

/-- A plane wave and its first reflection satisfy both cavity boundary conditions if twice
the projection of the cavity length onto the incident propagation direction is a period of
the incident profile. -/
lemma satisfiesBoundaryCondition_of_periodic
    (h : Function.Periodic E₀ (2 * C.length * ⟪s.unit, C.mirror.normal.unit⟫_ℝ)) :
    C.SatisfiesBoundaryCondition (planeWave E₀ c s + C.mirror.reflectedPlaneWave E₀ c s) := by
  rw [← C.mirror.reflectedElectricFieldAt_zero_planeWave]
  apply C.satisfiesBoundaryCondition_of_reflectedElectricFieldAt_eq_self
  rw [C.mirror.reflectedElectricFieldAt_zero_planeWave, reflectedElectricFieldAt_reflectedPlaneWave]
  exact congrArg (fun f => planeWave f c s) (funext h)

end Electromagnetism.PlaneParallelCavity
