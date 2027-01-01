/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.ScalarCurvature
public import PhyslibFrontier.Relativity.General.CoordinateMetric.EinsteinTensor
/-!

# The Einstein tensor of anti-de Sitter space

## i. Overview

The Einstein tensor `G_ab = R_ab - ½ R g_ab` is the curvature side of the Einstein equation, which
sets it equal to the energy and momentum of matter. It is built from the Ricci tensor `R_ab`, the
scalar curvature `R` and the metric `g_ab`.

This file gives the Einstein tensor of anti-de Sitter space in Poincaré coordinates. It is
proportional to the metric. The constant of proportionality is `d(d-1)/(2L²)`. Here `d` is the
number of coordinates along the boundary and `L` is the anti-de Sitter radius.

## ii. Key results

- `PoincareAdS.einsteinTensor` : the Einstein tensor.
- `PoincareAdS.einsteinTensor_eq` : the Einstein tensor is `d(d-1)/(2L²)` times the metric.

## iii. Table of contents

- A. The Einstein tensor

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equations (2.2)
  and (2.3), the Einstein equation of anti-de Sitter space,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The Einstein tensor

-/

/-- The Einstein tensor `G_ab = R_ab - ½ R g_ab` of the anti-de Sitter metric at the point `p`. -/
noncomputable def einsteinTensor (p : Option ι → ℝ) (a b : Option ι) : ℝ :=
  GeneralRelativity.einsteinTensor A.coordinateMetric p a b

lemma einsteinTensor_eq_ricciTensor_sub (p : Option ι → ℝ) (a b : Option ι) :
    A.einsteinTensor p a b =
      A.ricciTensor p a b - 1 / 2 * A.scalarCurvature p * A.metric p a b := rfl

/-- The Einstein tensor of anti-de Sitter space is the metric times `d(d-1)/(2L²)`, where `d` is
the number of boundary coordinates and `L` is the anti-de Sitter radius. -/
lemma einsteinTensor_eq {p : Option ι → ℝ} (hp : 0 < p none) (a b : Option ι) :
    A.einsteinTensor p a b =
      Fintype.card ι * (Fintype.card ι - 1) / (2 * A.radius ^ 2) * A.metric p a b := by
  rw [einsteinTensor_eq_ricciTensor_sub, A.ricciTensor_eq hp, A.scalarCurvature_eq hp]
  ring

end PoincareAdS

end GeneralRelativity
