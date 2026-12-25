/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.Basic
/-!

# The plane mirror perpendicular to the `x`-axis

## i. Overview

Physlib's harmonic wave `ElectromagneticPotential.harmonicWaveX` travels along the `x`-axis. The
`x`-coordinate of a point `x` is `x 0`. In this module we define the plane mirror at `x 0 = 0`,
whose normal is along the `x`-axis. It reflects the harmonic wave straight back.

This mirror reverses the `x`-coordinate of a point and keeps its other coordinates. The same
holds for the components of an electric field vector.

## ii. Key results

- `PlaneMirror.normalX` : the mirror at `x 0 = 0`.
- `PlaneMirror.normalX_reflect_apply_zero` and `PlaneMirror.normalX_reflect_apply_succ` : the
  coordinates of the mirror image of a point.
- `PlaneMirror.normalX_reflectField_apply_zero` and
  `PlaneMirror.normalX_reflectField_apply_succ` : the components of the mirror image of a field
  vector.

## iii. Table of contents

- A. The mirror at `x 0 = 0`
- B. Mirror images of points
- C. Mirror images of field vectors

## iv. References

* Wikipedia, Reflection (mathematics), section "Reflection through a hyperplane in n dimensions",
  the formula for the mirror image of a vector in the hyperplane through the origin with a given
  normal. For a normal along a coordinate axis it reverses that coordinate and keeps the others.
  <https://en.wikipedia.org/wiki/Reflection_(mathematics)#Reflection_through_a_hyperplane_in_n_dimensions>.
  [ref: wikipedia_reflection_mathematics]

-/

@[expose] public section

open Space

namespace Electromagnetism.PlaneMirror

variable {d : ℕ}

/-!

## A. The mirror at `x 0 = 0`

-/

/-- The plane mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of a point `x`. Its normal
is along the `x`-axis. -/
noncomputable def normalX : PlaneMirror d.succ := ⟨⟨basis 0, by simp⟩⟩

/-- The unit normal of the mirror at `x 0 = 0` is the basis vector along the `x`-axis. -/
lemma normalX_normal_unit : (normalX (d := d)).normal.unit = basis 0 := rfl

/-!

## B. Mirror images of points

-/

/-- The mirror at `x 0 = 0` reverses the `x`-coordinate `x 0` of a point. -/
lemma normalX_reflect_apply_zero (x : Space d.succ) : normalX.reflect x 0 = -x 0 := by
  simpa [normalX_normal_unit] using normalX.inner_reflect_normal x

/-- The mirror at `x 0 = 0` keeps the coordinates `x i.succ` of a point along the mirror. -/
lemma normalX_reflect_apply_succ (x : Space d.succ) (i : Fin d) :
    normalX.reflect x i.succ = x i.succ := by
  simp [reflect_apply, normalX_normal_unit, basis_apply, (Fin.succ_ne_zero i).symm]

/-!

## C. Mirror images of field vectors

-/

/-- The mirror at `x 0 = 0` reverses the `x`-component `E 0` of a field vector. -/
lemma normalX_reflectField_apply_zero (E : EuclideanSpace ℝ (Fin d.succ)) :
    normalX.reflectField E 0 = -E 0 := by
  rw [reflectField_apply, basis_repr_apply, normalX_reflect_apply_zero, basis_repr_symm_apply]

/-- The mirror at `x 0 = 0` keeps the components `E i.succ` of a field vector along the
mirror. -/
lemma normalX_reflectField_apply_succ (E : EuclideanSpace ℝ (Fin d.succ)) (i : Fin d) :
    normalX.reflectField E i.succ = E i.succ := by
  rw [reflectField_apply, basis_repr_apply, normalX_reflect_apply_succ, basis_repr_symm_apply]

end Electromagnetism.PlaneMirror
