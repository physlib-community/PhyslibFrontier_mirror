/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.ScalingDimensionPlus
/-!

# The smaller scaling dimension of a scalar field in anti-de Sitter space

## i. Overview

The mass–dimension relation `Δ (Δ - d) = m² L²` of the anti-de Sitter / conformal field theory
correspondence is a quadratic equation for the scaling dimension `Δ` of a scalar field of mass
`m`. Here `d` is the number of coordinates along the boundary and `L` is the anti-de Sitter
radius.

Its smaller root is `Δ₋ = d/2 - √(d²/4 + m² L²)`. Towards the boundary, where the Poincaré
coordinate `z` tends to zero, the solution `z^Δ₋` of the Klein–Gordon equation is the larger of
the two power-law solutions.

The two roots `Δ₊` and `Δ₋` add up to `d`. They are the only real scaling dimensions with the
given mass. They are real when the squared mass is at or above the Breitenlohner–Freedman bound
`-d²/(4L²)`, and they coincide exactly at the bound.

## ii. Key results

- `PoincareAdS.scalingDimensionMinus` : the smaller scaling dimension
  `Δ₋ = d/2 - √(d²/4 + m² L²)`.
- `PoincareAdS.scalingDimensionPlus_add_scalingDimensionMinus` : the two scaling dimensions add up
  to `d`.
- `PoincareAdS.scalarMassSquared_eq_iff_of_breitenlohnerFreedmanBound_le` : the
  two scaling dimensions are the only ones with the given mass.
- `PoincareAdS.scalingDimensionPlus_eq_scalingDimensionMinus_iff` : the two scaling dimensions
  coincide exactly at the Breitenlohner–Freedman bound.

## iii. Table of contents

- A. The smaller scaling dimension
- B. The mass–dimension relation
- C. Special values of the squared mass
- D. The two scaling dimensions of a squared mass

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

## A. The smaller scaling dimension

-/

/-- The smaller scaling dimension `Δ₋ = d/2 - √(d²/4 + m² L²)` of a scalar field in anti-de Sitter
space with squared mass `massSq = m²`. Here `d` is the number of boundary coordinates and `L` is
the anti-de Sitter radius. Below the Breitenlohner–Freedman bound the scaling dimension is not
real, and the value here is `d/2`. -/
noncomputable def scalingDimensionMinus (massSq : ℝ) : ℝ :=
  Fintype.card ι / 2 - √(Fintype.card ι ^ 2 / 4 + massSq * A.radius ^ 2)

/-- The two scaling dimensions of a scalar field in anti-de Sitter space add up to the number of
boundary coordinates. -/
lemma scalingDimensionPlus_add_scalingDimensionMinus (massSq : ℝ) :
    A.scalingDimensionPlus massSq + A.scalingDimensionMinus massSq = Fintype.card ι := by
  rw [scalingDimensionPlus, scalingDimensionMinus]
  ring

lemma scalingDimensionMinus_eq_card_sub_scalingDimensionPlus (massSq : ℝ) :
    A.scalingDimensionMinus massSq = Fintype.card ι - A.scalingDimensionPlus massSq :=
  eq_sub_of_add_eq' (A.scalingDimensionPlus_add_scalingDimensionMinus massSq)

/-- The smaller scaling dimension of a scalar field in anti-de Sitter space is at most half the
number of boundary coordinates. -/
lemma scalingDimensionMinus_le_card_div_two (massSq : ℝ) :
    A.scalingDimensionMinus massSq ≤ (Fintype.card ι / 2 : ℝ) :=
  sub_le_self _ (Real.sqrt_nonneg _)

/-!

## B. The mass–dimension relation

-/

/-- For a squared mass at or above the Breitenlohner–Freedman bound, the smaller scaling dimension
belongs to a scalar field in anti-de Sitter space with that squared mass. -/
lemma scalarMassSquared_scalingDimensionMinus {massSq : ℝ}
    (h : A.breitenlohnerFreedmanBound ≤ massSq) :
    A.scalarMassSquared (A.scalingDimensionMinus massSq) = massSq := by
  rw [A.scalingDimensionMinus_eq_card_sub_scalingDimensionPlus, A.scalarMassSquared_sub,
    A.scalarMassSquared_scalingDimensionPlus h]

/-- A scaling dimension of at most half the number of boundary coordinates is the smaller scaling
dimension of the squared mass of its scalar field in anti-de Sitter space. -/
lemma scalingDimensionMinus_scalarMassSquared {Δ : ℝ} (hΔ : Δ ≤ (Fintype.card ι / 2 : ℝ)) :
    A.scalingDimensionMinus (A.scalarMassSquared Δ) = Δ := by
  rw [A.scalingDimensionMinus_eq_card_sub_scalingDimensionPlus, ← A.scalarMassSquared_sub Δ,
    A.scalingDimensionPlus_scalarMassSquared (by linarith)]
  ring

/-!

## C. Special values of the squared mass

-/

/-- A massless scalar field in anti-de Sitter space has its smaller scaling dimension equal to
zero. -/
@[simp]
lemma scalingDimensionMinus_zero : A.scalingDimensionMinus 0 = 0 := by
  simp [A.scalingDimensionMinus_eq_card_sub_scalingDimensionPlus]

/-- A scalar field in anti-de Sitter space with squared mass at the Breitenlohner–Freedman bound
has its smaller scaling dimension equal to half the number of boundary coordinates. -/
@[simp]
lemma scalingDimensionMinus_breitenlohnerFreedmanBound :
    A.scalingDimensionMinus A.breitenlohnerFreedmanBound = Fintype.card ι / 2 := by
  rw [A.scalingDimensionMinus_eq_card_sub_scalingDimensionPlus,
    A.scalingDimensionPlus_breitenlohnerFreedmanBound]
  ring

/-!

## D. The two scaling dimensions of a squared mass

-/

/-- For a squared mass at or above the Breitenlohner–Freedman bound, a scalar field in anti-de
Sitter space has that squared mass exactly when its scaling dimension is the larger or the smaller
scaling dimension. -/
lemma scalarMassSquared_eq_iff_of_breitenlohnerFreedmanBound_le
    {massSq : ℝ} (h : A.breitenlohnerFreedmanBound ≤ massSq) (Δ : ℝ) :
    A.scalarMassSquared Δ = massSq ↔
      Δ = A.scalingDimensionPlus massSq ∨ Δ = A.scalingDimensionMinus massSq := by
  refine ⟨fun hΔ => ?_, ?_⟩
  · rcases le_total (Fintype.card ι / 2 : ℝ) Δ with hle | hle
    · exact Or.inl (hΔ ▸ (A.scalingDimensionPlus_scalarMassSquared hle).symm)
    · exact Or.inr (hΔ ▸ (A.scalingDimensionMinus_scalarMassSquared hle).symm)
  · rintro (rfl | rfl)
    · exact A.scalarMassSquared_scalingDimensionPlus h
    · exact A.scalarMassSquared_scalingDimensionMinus h

/-- The two scaling dimensions of a scalar field in anti-de Sitter space, with squared mass at or
above the Breitenlohner–Freedman bound, coincide exactly when the squared mass is at the bound. -/
lemma scalingDimensionPlus_eq_scalingDimensionMinus_iff {massSq : ℝ}
    (h : A.breitenlohnerFreedmanBound ≤ massSq) :
    A.scalingDimensionPlus massSq = A.scalingDimensionMinus massSq ↔
      massSq = A.breitenlohnerFreedmanBound := by
  refine ⟨fun heq => ?_, fun heq => by simp [heq]⟩
  have hhalf : A.scalingDimensionPlus massSq = Fintype.card ι / 2 := by
    linarith [A.scalingDimensionPlus_add_scalingDimensionMinus massSq]
  rw [← A.scalarMassSquared_scalingDimensionPlus h,
    A.scalarMassSquared_eq_breitenlohnerFreedmanBound_iff, hhalf]

end PoincareAdS

end GeneralRelativity
