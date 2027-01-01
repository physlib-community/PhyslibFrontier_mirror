/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.BreitenlohnerFreedmanBound
/-!

# The larger scaling dimension of a scalar field in anti-de Sitter space

## i. Overview

In the anti-de Sitter / conformal field theory correspondence, a scalar field of mass `m` in
anti-de Sitter space describes an operator of the boundary theory. The scaling dimension `Δ` of
the operator obeys the mass–dimension relation `Δ (Δ - d) = m² L²`. Here `d` is the number of
coordinates along the boundary and `L` is the anti-de Sitter radius.

The relation is a quadratic equation for the scaling dimension. Its larger root is
`Δ₊ = d/2 + √(d²/4 + m² L²)`. It is real when the squared mass is at or above the
Breitenlohner–Freedman bound `-d²/(4L²)`. It is the dimension of the operator in the standard
form of the correspondence. A massless field has `Δ₊ = d`.

## ii. Key results

- `PoincareAdS.scalingDimensionPlus` : the larger scaling dimension `Δ₊ = d/2 + √(d²/4 + m² L²)`.
- `PoincareAdS.scalarMassSquared_scalingDimensionPlus` : the larger scaling dimension obeys the
  mass–dimension relation.
- `PoincareAdS.scalingDimensionPlus_scalarMassSquared` : a scaling dimension of at least `d/2` is
  the larger scaling dimension of its squared mass.

## iii. Table of contents

- A. The larger scaling dimension
- B. The mass–dimension relation
- C. Special values of the squared mass

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 4.1, equations
  (4.38) and (4.39) and the comments on the scaling dimension after them,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S4.SS1>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] (A : PoincareAdS ι)

/-!

## A. The larger scaling dimension

-/

/-- The larger scaling dimension `Δ₊ = d/2 + √(d²/4 + m² L²)` of a scalar field in anti-de Sitter
space with squared mass `massSq = m²`. Here `d` is the number of boundary coordinates and `L` is
the anti-de Sitter radius. Below the Breitenlohner–Freedman bound the scaling dimension is not
real, and the value here is `d/2`. -/
noncomputable def scalingDimensionPlus (massSq : ℝ) : ℝ :=
  Fintype.card ι / 2 + √(Fintype.card ι ^ 2 / 4 + massSq * A.radius ^ 2)

/-- The larger scaling dimension of a scalar field in anti-de Sitter space is at least half the
number of boundary coordinates. -/
lemma card_div_two_le_scalingDimensionPlus (massSq : ℝ) :
    (Fintype.card ι / 2 : ℝ) ≤ A.scalingDimensionPlus massSq :=
  le_add_of_nonneg_right (Real.sqrt_nonneg _)

/-!

## B. The mass–dimension relation

-/

/-- For a squared mass at or above the Breitenlohner–Freedman bound, the larger scaling dimension
belongs to a scalar field in anti-de Sitter space with that squared mass. -/
lemma scalarMassSquared_scalingDimensionPlus {massSq : ℝ}
    (h : A.breitenlohnerFreedmanBound ≤ massSq) :
    A.scalarMassSquared (A.scalingDimensionPlus massSq) = massSq := by
  have hD : (0 : ℝ) ≤ Fintype.card ι ^ 2 / 4 + massSq * A.radius ^ 2 := by
    linarith [(A.breitenlohnerFreedmanBound_le_iff massSq).mp h]
  refine ((A.eq_scalarMassSquared_iff massSq _).mpr ?_).symm
  rw [scalingDimensionPlus]
  linear_combination Real.sq_sqrt hD

/-- A scaling dimension of at least half the number of boundary coordinates is the larger scaling
dimension of the squared mass of its scalar field in anti-de Sitter space. -/
lemma scalingDimensionPlus_scalarMassSquared {Δ : ℝ} (hΔ : (Fintype.card ι / 2 : ℝ) ≤ Δ) :
    A.scalingDimensionPlus (A.scalarMassSquared Δ) = Δ := by
  have hsq : (Fintype.card ι ^ 2 / 4 : ℝ) + A.scalarMassSquared Δ * A.radius ^ 2 =
      (Δ - Fintype.card ι / 2) ^ 2 := by
    rw [A.scalarMassSquared_mul_radius_sq]
    ring
  rw [scalingDimensionPlus, hsq, Real.sqrt_sq (sub_nonneg.mpr hΔ)]
  ring

/-!

## C. Special values of the squared mass

-/

/-- A massless scalar field in anti-de Sitter space has its larger scaling dimension equal to the
number of boundary coordinates. -/
@[simp]
lemma scalingDimensionPlus_zero : A.scalingDimensionPlus 0 = Fintype.card ι := by
  have hsq : (Fintype.card ι ^ 2 / 4 : ℝ) = (Fintype.card ι / 2) ^ 2 := by ring
  rw [scalingDimensionPlus, zero_mul, add_zero, hsq, Real.sqrt_sq (by positivity)]
  ring

/-- A scalar field in anti-de Sitter space with squared mass at the Breitenlohner–Freedman bound
has its larger scaling dimension equal to half the number of boundary coordinates. -/
@[simp]
lemma scalingDimensionPlus_breitenlohnerFreedmanBound :
    A.scalingDimensionPlus A.breitenlohnerFreedmanBound = Fintype.card ι / 2 := by
  rw [scalingDimensionPlus, A.breitenlohnerFreedmanBound_mul_radius_sq, add_neg_cancel,
    Real.sqrt_zero, add_zero]

end PoincareAdS

end GeneralRelativity
