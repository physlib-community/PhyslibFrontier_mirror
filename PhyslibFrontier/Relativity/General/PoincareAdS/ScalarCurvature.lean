/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.RicciTensor
public import PhyslibFrontier.Relativity.General.CoordinateMetric.ScalarCurvature
/-!

# The scalar curvature of anti-de Sitter space

## i. Overview

The scalar curvature `R = g^ab R_ab` is the simplest measure of how curved spacetime is. It is the
trace of the Ricci tensor `R_ab`, taken with the inverse metric `g^ab`.

This file gives the scalar curvature of anti-de Sitter space in Poincaré coordinates. Anti-de
Sitter space has constant negative curvature. Its scalar curvature is `-d(d+1)/L²` at every point.
Here `d` is the number of coordinates along the boundary and `L` is the anti-de Sitter radius.

## ii. Key results

- `PoincareAdS.scalarCurvature` : the scalar curvature.
- `PoincareAdS.scalarCurvature_eq` : the scalar curvature is `-d(d+1)/L²`.

## iii. Table of contents

- A. The scalar curvature

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equation (2.3),
  the Ricci tensor of anti-de Sitter space, whose trace is the scalar curvature,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The scalar curvature

-/

/-- The scalar curvature `R = g^ab R_ab` of the anti-de Sitter metric at the point `p`. -/
noncomputable def scalarCurvature (p : Option ι → ℝ) : ℝ :=
  GeneralRelativity.scalarCurvature A.coordinateMetric p

/-- The scalar curvature of anti-de Sitter space is `-d(d+1)/L²`, where `d` is the number of
boundary coordinates and `L` is the anti-de Sitter radius. -/
lemma scalarCurvature_eq {p : Option ι → ℝ} (hp : 0 < p none) :
    A.scalarCurvature p = -(Fintype.card ι * (Fintype.card ι + 1) / A.radius ^ 2) := by
  rw [scalarCurvature, GeneralRelativity.scalarCurvature_of_ricciTensor_eq
    (A.mem_coordinateMetric_domain.mpr hp) (A.ricciTensor_coordinateMetric_eq hp)]
  simp only [Fintype.card_option, Nat.cast_add, Nat.cast_one]
  ring

end PoincareAdS

end GeneralRelativity
