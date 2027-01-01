/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.ScalarMassSquared
/-!

# The Breitenlohner–Freedman bound

## i. Overview

In flat space a scalar field with negative squared mass is unstable. In anti-de Sitter space a
field is stable as long as its squared mass is not too negative. The lowest allowed value is the
Breitenlohner–Freedman bound `m² ≥ -d²/(4L²)`. Here `d` is the number of coordinates along the
boundary and `L` is the anti-de Sitter radius.

The bound comes from the mass–dimension relation `m² L² = Δ (Δ - d)` between the squared mass `m²`
and the scaling dimension `Δ` of the field. Completing the square gives
`m² = (Δ - d/2)² / L² - d²/(4L²)`. A real scaling dimension therefore exists exactly when the
squared mass is at or above the bound. The bound itself is reached at `Δ = d/2`.

## ii. Key results

- `PoincareAdS.breitenlohnerFreedmanBound` : the bound `-d²/(4L²)` on the squared mass.
- `PoincareAdS.breitenlohnerFreedmanBound_le_scalarMassSquared` : every real scaling dimension
  gives a squared mass at or above the bound.
- `PoincareAdS.exists_scalarMassSquared_eq_iff` : a real scaling dimension exists exactly when the
  squared mass is at or above the bound.

## iii. Table of contents

- A. The bound
- B. The squared mass of a real scaling dimension

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 4.1, item 2 of
  the comments on the scaling dimension after equation (4.39),
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S4.SS1>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] (A : PoincareAdS ι)

/-!

## A. The bound

-/

/-- The Breitenlohner–Freedman bound `-d²/(4L²)`, the lowest squared mass of a scalar field in
anti-de Sitter space that has a real scaling dimension. Here `d` is the number of boundary
coordinates and `L` is the anti-de Sitter radius. -/
noncomputable def breitenlohnerFreedmanBound : ℝ :=
  -(Fintype.card ι ^ 2 / (4 * A.radius ^ 2))

lemma breitenlohnerFreedmanBound_mul_radius_sq :
    A.breitenlohnerFreedmanBound * A.radius ^ 2 = -(Fintype.card ι ^ 2 / 4) := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  rw [breitenlohnerFreedmanBound]
  field_simp

/-- A squared mass is at or above the Breitenlohner–Freedman bound exactly when, in units of the
anti-de Sitter radius, it is at least minus the square of half the number of boundary
coordinates. -/
lemma breitenlohnerFreedmanBound_le_iff (massSq : ℝ) :
    A.breitenlohnerFreedmanBound ≤ massSq ↔
      -(Fintype.card ι ^ 2 / 4 : ℝ) ≤ massSq * A.radius ^ 2 := by
  rw [← A.breitenlohnerFreedmanBound_mul_radius_sq]
  exact (mul_le_mul_iff_left₀ (pow_pos A.radius_pos 2)).symm

/-!

## B. The squared mass of a real scaling dimension

-/

/-- The squared mass of a scalar field in anti-de Sitter space lies above the
Breitenlohner–Freedman bound by the square of the distance of its scaling dimension from half the
number of boundary coordinates, in units of the anti-de Sitter radius. -/
lemma scalarMassSquared_sub_breitenlohnerFreedmanBound (Δ : ℝ) :
    A.scalarMassSquared Δ - A.breitenlohnerFreedmanBound =
      (Δ - Fintype.card ι / 2) ^ 2 / A.radius ^ 2 := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  rw [scalarMassSquared, breitenlohnerFreedmanBound]
  field_simp
  ring

/-- Every real scaling dimension gives a scalar field in anti-de Sitter space whose squared mass
is at or above the Breitenlohner–Freedman bound. -/
lemma breitenlohnerFreedmanBound_le_scalarMassSquared (Δ : ℝ) :
    A.breitenlohnerFreedmanBound ≤ A.scalarMassSquared Δ := by
  rw [← sub_nonneg, A.scalarMassSquared_sub_breitenlohnerFreedmanBound]
  positivity

/-- A scalar field in anti-de Sitter space has its squared mass at the Breitenlohner–Freedman
bound exactly when its scaling dimension is half the number of boundary coordinates. -/
lemma scalarMassSquared_eq_breitenlohnerFreedmanBound_iff (Δ : ℝ) :
    A.scalarMassSquared Δ = A.breitenlohnerFreedmanBound ↔ Δ = Fintype.card ι / 2 := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  rw [← sub_eq_zero, A.scalarMassSquared_sub_breitenlohnerFreedmanBound]
  simp [hL, sub_eq_zero]

/-- A real scaling dimension with a given squared mass exists in anti-de Sitter space exactly when
the squared mass is at or above the Breitenlohner–Freedman bound. -/
lemma exists_scalarMassSquared_eq_iff (massSq : ℝ) :
    (∃ Δ : ℝ, A.scalarMassSquared Δ = massSq) ↔ A.breitenlohnerFreedmanBound ≤ massSq := by
  refine ⟨fun ⟨Δ, hΔ⟩ => hΔ ▸ A.breitenlohnerFreedmanBound_le_scalarMassSquared Δ, fun h => ?_⟩
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  refine ⟨Fintype.card ι / 2 + A.radius * √(massSq - A.breitenlohnerFreedmanBound), ?_⟩
  have hsub := A.scalarMassSquared_sub_breitenlohnerFreedmanBound
    (Fintype.card ι / 2 + A.radius * √(massSq - A.breitenlohnerFreedmanBound))
  rw [add_sub_cancel_left, mul_pow, Real.sq_sqrt (sub_nonneg.mpr h),
    mul_div_cancel_left₀ _ (pow_ne_zero 2 hL)] at hsub
  linarith

end PoincareAdS

end GeneralRelativity
