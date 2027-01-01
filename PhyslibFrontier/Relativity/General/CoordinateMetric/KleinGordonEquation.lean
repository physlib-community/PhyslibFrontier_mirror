/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.CoordinateMetric.LaplaceBeltrami
/-!

# The Klein–Gordon equation for a coordinate metric

## i. Overview

A free scalar field `φ` of mass `m` in curved spacetime obeys the Klein–Gordon equation
`(□ - m²) φ = 0`. Here `□` is the Laplace–Beltrami operator of the metric. The sign is that of a
metric in which spacelike directions are positive.

The equation involves the mass only through its square. The squared mass is therefore the
parameter. It may be negative, as it is for some stable fields in anti-de Sitter space.

A field solves the Klein–Gordon equation exactly when the Laplace–Beltrami operator multiplies it
by the squared mass. A field that is not zero everywhere solves the equation for at most one value
of the squared mass.

## ii. Key results

- `GeneralRelativity.KleinGordonEquation` : the Klein–Gordon equation for a scalar field.
- `GeneralRelativity.kleinGordonEquation_iff_laplaceBeltrami_eq` : the equation as an eigenvalue
  equation for the Laplace–Beltrami operator.
- `GeneralRelativity.KleinGordonEquation.unique` : the squared mass of a solution is unique.

## iii. Table of contents

- A. The Klein–Gordon equation
- B. Uniqueness of the squared mass

## iv. References

* Wikipedia, Klein–Gordon equation, section Klein–Gordon equation in curved spacetime. The sign
  there is that of a metric in which timelike directions are positive.
  <https://en.wikipedia.org/wiki/Klein%E2%80%93Gordon_equation#Klein%E2%80%93Gordon_equation_in_curved_spacetime>.
  [ref: wikipedia_klein_gordon_equation]

-/

@[expose] public section

namespace GeneralRelativity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-!

## A. The Klein–Gordon equation

-/

/-- The Klein–Gordon equation `(□ - m²) φ = 0` for a scalar field `φ` with squared mass
`massSq = m²`, where `□` is the Laplace–Beltrami operator of a coordinate metric. It is imposed at
every point of the region on which the metric is defined. -/
def KleinGordonEquation (g : CoordinateMetric ι) (massSq : ℝ) (φ : (ι → ℝ) → ℝ) : Prop :=
  ∀ p ∈ g.domain, laplaceBeltrami g φ p - massSq * φ p = 0

lemma kleinGordonEquation_iff (g : CoordinateMetric ι) (massSq : ℝ) (φ : (ι → ℝ) → ℝ) :
    KleinGordonEquation g massSq φ ↔
      ∀ p ∈ g.domain, laplaceBeltrami g φ p - massSq * φ p = 0 := Iff.rfl

/-- A scalar field solves the Klein–Gordon equation exactly when the Laplace–Beltrami operator
multiplies it by its squared mass. -/
lemma kleinGordonEquation_iff_laplaceBeltrami_eq (g : CoordinateMetric ι) (massSq : ℝ)
    (φ : (ι → ℝ) → ℝ) :
    KleinGordonEquation g massSq φ ↔ ∀ p ∈ g.domain, laplaceBeltrami g φ p = massSq * φ p := by
  simp only [kleinGordonEquation_iff, sub_eq_zero]

/-- A constant scalar field solves the massless Klein–Gordon equation. -/
lemma kleinGordonEquation_zero_const (g : CoordinateMetric ι) (k : ℝ) :
    KleinGordonEquation g 0 (fun _ => k) := by
  simp [kleinGordonEquation_iff]

/-!

## B. Uniqueness of the squared mass

-/

/-- A scalar field that is nonzero at some point of spacetime solves the Klein–Gordon equation for
at most one value of the squared mass. -/
lemma KleinGordonEquation.unique {g : CoordinateMetric ι} {massSq massSq' : ℝ}
    {φ : (ι → ℝ) → ℝ} {p : ι → ℝ} (hp : p ∈ g.domain) (hφ : φ p ≠ 0)
    (h : KleinGordonEquation g massSq φ) (h' : KleinGordonEquation g massSq' φ) :
    massSq = massSq' := by
  have hmul : (massSq - massSq') * φ p = 0 := by
    linear_combination h' p hp - h p hp
  simpa [sub_eq_zero, hφ] using hmul

end GeneralRelativity
