/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.NormalX
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.Basic
/-!

# The plane-parallel cavity along the `x`-axis

## i. Overview

In this module we define the plane-parallel cavity of length `L` along the `x`-axis. Its mirrors
are the planes `x 0 = -L` and `x 0 = 0`, where `x 0` is the `x`-coordinate of a point `x`. The
mirror at `x 0 = 0` is `PlaneMirror.normalX`. Physlib's harmonic wave
`ElectromagneticPotential.harmonicWaveX` travels along this cavity.

## ii. Key results

- `PlaneParallelCavity.normalX` : the cavity between the planes `x 0 = -L` and `x 0 = 0`.

## iii. Table of contents

- A. The cavity along the `x`-axis

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.7 (resonant cavities with plane
  conducting end faces perpendicular to an axis). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

variable {d : ℕ}

/-!

## A. The cavity along the `x`-axis

-/

/-- The cavity of length `L` between the planes `x 0 = -L` and `x 0 = 0`, where `x 0` is the
`x`-coordinate of a point `x`. -/
noncomputable def normalX (L : ℝ) (hL : 0 < L) : PlaneParallelCavity d.succ where
  mirror := PlaneMirror.normalX
  length := L
  length_pos := hL

/-- The first mirror of the cavity along the `x`-axis is the plane mirror through the origin with
its normal along the `x`-axis. -/
lemma normalX_mirror {L : ℝ} (hL : 0 < L) :
    (normalX L hL : PlaneParallelCavity d.succ).mirror = PlaneMirror.normalX := rfl

/-- The distance between the mirrors of the cavity of length `L` along the `x`-axis is `L`. -/
lemma normalX_length {L : ℝ} (hL : 0 < L) :
    (normalX L hL : PlaneParallelCavity d.succ).length = L := rfl

/-- The second mirror of the cavity of length `L` along the `x`-axis is the plane `x 0 = -L`,
where `x 0` is the `x`-coordinate of a point `x`. -/
lemma mem_normalX_secondPlane_iff {L : ℝ} (hL : 0 < L) {x : Space d.succ} :
    x ∈ (normalX L hL).secondPlane ↔ x 0 = -L := by
  simp [mem_secondPlane_iff, normalX_mirror, normalX_length, PlaneMirror.normalX_normal_unit]

end Electromagnetism.PlaneParallelCavity
