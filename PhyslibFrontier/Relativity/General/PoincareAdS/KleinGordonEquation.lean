/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.ScalarMassSquared
public import PhyslibFrontier.Relativity.General.CoordinateMetric.KleinGordonEquation
/-!

# The Klein–Gordon equation in anti-de Sitter space

## i. Overview

A free scalar field `φ` of mass `m` in anti-de Sitter space obeys the Klein–Gordon equation
`(□ - m²) φ = 0`. Here `□` is the Laplace–Beltrami operator of the anti-de Sitter metric.

Towards the boundary the field behaves as a power `φ ∼ z^Δ` of the Poincaré coordinate `z`, which
tends to zero there. The power `Δ` is the scaling dimension. In the anti-de Sitter / conformal field
theory correspondence it fixes the dimension of the operator that the field describes.

The field `z^Δ` solves the Klein–Gordon equation exactly when `Δ (Δ - d) = m² L²`. This is the
mass–dimension relation of the correspondence. Here `d` is the number of coordinates along the
boundary and `L` is the anti-de Sitter radius.

## ii. Key results

- `PoincareAdS.kleinGordonEquation_coordinateMetric_rpow` : the field `z^Δ` solves the Klein–Gordon
  equation with squared mass `Δ (Δ - d) / L²`.
- `PoincareAdS.kleinGordonEquation_coordinateMetric_rpow_iff` : the field `z^Δ` solves the
  Klein–Gordon equation exactly when `Δ (Δ - d) = m² L²`.

## iii. Table of contents

- A. The Klein–Gordon equation for a power of the Poincaré coordinate

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 4.1, equations
  (4.36) to (4.38), the relation between the mass and the scaling dimension,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S4.SS1>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The Klein–Gordon equation for a power of the Poincaré coordinate

-/

/-- In anti-de Sitter space the scalar field `z^Δ`, a power of the Poincaré coordinate `z`, solves
the Klein–Gordon equation with the squared mass of a scalar field with scaling dimension `Δ`. -/
lemma kleinGordonEquation_coordinateMetric_rpow (Δ : ℝ) :
    KleinGordonEquation A.coordinateMetric (A.scalarMassSquared Δ) (fun q => q none ^ Δ) := by
  rw [kleinGordonEquation_iff_laplaceBeltrami_eq]
  exact fun p hp => A.laplaceBeltrami_rpow (A.mem_coordinateMetric_domain.mp hp) Δ

/-- In anti-de Sitter space the scalar field `z^Δ`, a power of the Poincaré coordinate `z`, solves
the Klein–Gordon equation exactly when its squared mass and the scaling dimension `Δ` obey the
mass–dimension relation of the anti-de Sitter / conformal field theory correspondence. -/
lemma kleinGordonEquation_coordinateMetric_rpow_iff (massSq Δ : ℝ) :
    KleinGordonEquation A.coordinateMetric massSq (fun q => q none ^ Δ) ↔
      Δ * (Δ - Fintype.card ι) = massSq * A.radius ^ 2 := by
  rw [← A.eq_scalarMassSquared_iff]
  refine ⟨fun h => ?_, fun h => h ▸ A.kleinGordonEquation_coordinateMetric_rpow Δ⟩
  exact h.unique (p := fun _ => 1) (A.mem_coordinateMetric_domain.mpr one_pos) (by simp)
    (A.kleinGordonEquation_coordinateMetric_rpow Δ)

end PoincareAdS

end GeneralRelativity
