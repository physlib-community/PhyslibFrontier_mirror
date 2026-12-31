/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.RoundTripTime
/-!

# Ray paths between parallel mirrors

## i. Overview

A ray starts on the second mirror and heads towards the first. Its path length
between mirrors is the mirror spacing divided by the cosine of the incidence angle.
Specular reflection reverses the normal velocity but preserves the crossing time.

## ii. Key results

- `add_smul_mem_plane_iff` : unique first strike along the incident ray.
- `add_smul_mem_secondPlane_iff` : unique return along the reflected ray.

## iii. Table of contents

- A. One-way distance
- B. Intersections with the mirrors
- C. Flight time

## iv. References

* Wikipedia contributors, Optical cavity, resonator types (plane-parallel cavity).
  <https://en.wikipedia.org/wiki/Optical_cavity#Resonator_types>. [ref: wikipedia_optical_cavity]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open Space
open scoped InnerProductSpace

variable {d : ℕ} (C : PlaneParallelCavity d)

/-!

## A. One-way distance

-/

/-- The signed distance along direction `s` from the second mirror to the first.
It is positive for rays heading towards the first mirror. At grazing incidence there
is no crossing and the formula returns zero. -/
noncomputable def rayLegLength (s : Direction d) : ℝ :=
  C.length / ⟪s.unit, C.mirror.normal.unit⟫_ℝ

lemma rayLegLength_def (s : Direction d) :
    C.rayLegLength s = C.length / ⟪s.unit, C.mirror.normal.unit⟫_ℝ := rfl

/-- A normally incident ray travels the mirror spacing in each crossing. -/
@[simp]
lemma rayLegLength_normal : C.rayLegLength C.mirror.normal = C.length := by
  simp [rayLegLength_def, C.mirror.normal.norm]

variable {s : Direction d} (hs : 0 < ⟪s.unit, C.mirror.normal.unit⟫_ℝ)

include hs

lemma rayLegLength_pos : 0 < C.rayLegLength s := div_pos C.length_pos hs

/-- The projection of one ray segment on the cavity normal equals the mirror spacing. -/
lemma rayLegLength_mul_inner :
    C.rayLegLength s * ⟪s.unit, C.mirror.normal.unit⟫_ℝ = C.length := by
  rw [rayLegLength_def, div_mul_cancel₀ _ hs.ne']

/-- No crossing is shorter than the mirror spacing. -/
lemma length_le_rayLegLength : C.length ≤ C.rayLegLength s := by
  have h := real_inner_le_norm s.unit C.mirror.normal.unit
  rw [s.norm, C.mirror.normal.norm, one_mul] at h
  exact (C.rayLegLength_mul_inner hs).symm.le.trans
    (mul_le_of_le_one_right (C.rayLegLength_pos hs).le h)

/-!

## B. Intersections with the mirrors

-/

/-- A ray from the second mirror reaches the first exactly at the one-way distance. -/
lemma add_smul_mem_plane_iff {x : Space d} (hx : x ∈ C.secondPlane) (r : ℝ) :
    x + r • s.unit ∈ C.mirror.plane ↔ r = C.rayLegLength s := by
  rw [C.mirror.mem_plane_iff, inner_add_left, real_inner_smul_left,
    C.mem_secondPlane_iff.mp hx, rayLegLength_def, eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith

/-- The reflected ray reaches the second mirror after the same distance as the incident ray. -/
lemma add_smul_mem_secondPlane_iff {y : Space d} (hy : y ∈ C.mirror.plane) (r : ℝ) :
    y + r • (C.mirror.reflectDirection s).unit ∈ C.secondPlane ↔ r = C.rayLegLength s := by
  rw [mem_secondPlane_iff, inner_add_left, real_inner_smul_left,
    C.mirror.mem_plane_iff.mp hy, C.mirror.inner_reflectDirection_normal,
    rayLegLength_def, eq_div_iff hs.ne']
  constructor <;> intro h <;> linarith

/-!

## C. Flight time

-/

/-- The oblique flight time for two crossings is the normal round-trip time divided
by the cosine of the incidence angle. -/
lemma two_mul_rayLegLength_div_eq_roundTripTime_div (c : SpeedOfLight) :
    2 * C.rayLegLength s / c = C.roundTripTime c / ⟪s.unit, C.mirror.normal.unit⟫_ℝ := by
  have := c.val_pos
  rw [roundTripTime_def, rayLegLength_def]
  field_simp

/-- Normal incidence minimizes the time to cross the cavity twice. -/
lemma roundTripTime_le (c : SpeedOfLight) : C.roundTripTime c ≤ 2 * C.rayLegLength s / c := by
  rw [roundTripTime_def]
  exact div_le_div_of_nonneg_right (by linarith [C.length_le_rayLegLength hs]) c.val_pos.le

end Electromagnetism.PlaneParallelCavity
