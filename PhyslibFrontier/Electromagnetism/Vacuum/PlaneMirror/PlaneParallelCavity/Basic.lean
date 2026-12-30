/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ReflectAt
/-!

# Plane-parallel cavities

## i. Overview

An optical cavity traps light between mirrors. Cavities are a main part of every laser. The
simplest one is the plane-parallel cavity, also called the Fabry–Pérot cavity. It consists of two
flat, parallel mirrors facing each other.

In this module we define this cavity for perfectly conducting mirrors. The first mirror is a
`PlaneMirror`, which passes through the origin. The second mirror is parallel to it, on the side
opposite to its normal. The distance between the two mirrors is the length of the cavity.

## ii. Key results

- `PlaneParallelCavity` : two parallel plane mirrors a given distance apart.
- `PlaneParallelCavity.secondPlane` : the plane of the second mirror.

## iii. Table of contents

- A. The cavity
- B. The plane of the second mirror

## iv. References

* Wikipedia contributors, Optical cavity, section Resonator types (the plane-parallel or
  Fabry–Pérot cavity, made of two opposing flat mirrors).
  <https://en.wikipedia.org/wiki/Optical_cavity#Resonator_types>. [ref: wikipedia_optical_cavity]

-/

@[expose] public section

namespace Electromagnetism

open Space
open scoped InnerProductSpace

/-!

## A. The cavity

-/

/-- A plane-parallel cavity in `d`-dimensional space. It consists of two flat, parallel, perfectly
conducting mirrors facing each other. -/
structure PlaneParallelCavity (d : ℕ) where
  /-- The first mirror, which passes through the origin. Its normal points out of the cavity. -/
  mirror : PlaneMirror d
  /-- The distance between the two mirrors. -/
  length : ℝ
  length_pos : 0 < length

namespace PlaneParallelCavity

variable {d : ℕ} (C : PlaneParallelCavity d)

/-!

## B. The plane of the second mirror

-/

/-- The plane of the second mirror of the cavity. It is parallel to the first mirror. Its distance
from the first mirror is the length of the cavity. -/
def secondPlane : Set (Space d) := {x | ⟪x, C.mirror.normal.unit⟫_ℝ = -C.length}

/-- A point lies on the second mirror exactly when its component along the normal of the first
mirror is minus the length of the cavity. -/
lemma mem_secondPlane_iff {x : Space d} :
    x ∈ C.secondPlane ↔ ⟪x, C.mirror.normal.unit⟫_ℝ = -C.length := Iff.rfl

/-- The second mirror consists of the fixed points of reflection at the negative cavity
length along the first mirror's normal. -/
lemma mem_secondPlane_iff_reflectAt_eq_self {x : Space d} :
    x ∈ C.secondPlane ↔ C.mirror.reflectAt (-C.length) x = x := by
  rw [mem_secondPlane_iff, C.mirror.reflectAt_eq_self_iff]

end PlaneParallelCavity

end Electromagnetism
