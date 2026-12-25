/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.Basic
public import PhyslibFrontier.SpaceAndTime.Space.Direction
public import Physlib.ClassicalMechanics.WaveEquation.Basic
/-!

# The law of reflection at a plane mirror

## i. Overview

A plane mirror reflects a wave travelling in a given direction into a wave travelling in the
mirror image of that direction. In this module we define this reflected direction.

The component of the reflected direction along the normal of the mirror is reversed, and its
components along the mirror are kept. This is the law of reflection. The angle of reflection
equals the angle of incidence, and the reflected direction lies in the plane of incidence.

On the mirror, a plane wave travelling in the reflected direction has the same phase as one
travelling in the incident direction. Conversely, a direction with the same components along the
mirror as the incident direction is the incident direction or the reflected one. The module
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.SatisfiesBoundaryCondition` uses this to
derive the law of reflection from the boundary condition at the mirror.

## ii. Key results

- `PlaneMirror.reflectDirection` : the direction of the reflected wave.
- `PlaneMirror.law_of_reflection` : the law of reflection.
- `PlaneMirror.eq_or_eq_reflectDirection` : a direction with the same components along the mirror
  as the incident direction is the incident direction or the reflected one.
- `PlaneMirror.planeWave_reflectDirection_of_mem_plane` : on the mirror the reflected and the
  incident plane waves have the same phase.

## iii. Table of contents

- A. The reflected direction
- B. The law of reflection
- C. Matching of phases on the mirror

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 7.3 (law of reflection from the
  matching of phases on the surface). [ref: jackson1999classical]
* Wikipedia, Specular reflection, section "Law of reflection", subsection "Vector formulation",
  the direction of the reflected ray from the incident direction and the normal of the surface.
  <https://en.wikipedia.org/wiki/Specular_reflection#Vector_formulation>.
  [ref: wikipedia_specular_reflection]

-/

@[expose] public section

open Space ClassicalMechanics
open scoped InnerProductSpace

namespace Electromagnetism.PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-!

## A. The reflected direction

-/

/-- The direction of the wave reflected by the mirror, the mirror image of the direction of
the incident wave. -/
noncomputable def reflectDirection (s : Direction d) : Direction d where
  unit := M.reflect s.unit
  norm := by rw [LinearIsometryEquiv.norm_map, s.norm]

/-- The unit vector of the reflected direction is the mirror image of the unit vector of the
incident direction. -/
lemma reflectDirection_unit (s : Direction d) :
    (M.reflectDirection s).unit = M.reflect s.unit := rfl

/-!

## B. The law of reflection

-/

/-- The component of the reflected direction along the normal of the mirror is minus that of the
incident direction. -/
lemma inner_reflectDirection_normal (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ :=
  M.inner_reflect_normal s.unit

/-- The part of the reflected direction along the mirror is that of the incident direction, so
the reflected direction lies in the plane of incidence. -/
lemma reflectDirection_sub_inner_normal (s : Direction d) :
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit := by
  rw [inner_reflectDirection_normal, reflectDirection_unit, reflect_apply]
  module

/-- The law of reflection. The reflected direction has its component along the normal of the
mirror reversed and its part along the mirror kept, so the angle of reflection equals the angle
of incidence. -/
lemma law_of_reflection (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ ∧
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit :=
  ⟨M.inner_reflectDirection_normal s, M.reflectDirection_sub_inner_normal s⟩

/-!

## C. Matching of phases on the mirror

-/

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

end Electromagnetism.PlaneMirror
