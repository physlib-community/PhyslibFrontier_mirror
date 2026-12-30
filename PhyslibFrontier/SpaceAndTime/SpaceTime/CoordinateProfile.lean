/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian

/-!
# Coordinate profiles of spacetime fields

## i. Overview

A coordinate profile records how a field varies along one inertial coordinate line.
The displacement parameter vanishes at the chosen event.

## ii. Key results

- `SpaceTime.deriv_coordinateProfile` : differentiation along a coordinate line
  gives the corresponding partial derivative restricted to that line.

## iii. Table of contents

- A. Coordinate profiles

## iv. References

* Wikipedia contributors, D'Alembert operator, introduction, metric conventions.
  <https://en.wikipedia.org/wiki/D%27Alembert_operator>. [ref: wikipedia_dalembert_operator]

-/

@[expose] public section

noncomputable section

namespace SpaceTime

/-!
## A. Coordinate profiles
-/

/-- Restriction of a spacetime field to a coordinate line through the event `x`,
parametrized by displacement from that event. -/
def coordinateProfile (φ : SpaceTime 3 → ℂ) (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3)
    (t : ℝ) : ℂ := φ (x + t • Lorentz.Vector.basis μ)

lemma deriv_coordinateProfile {φ : SpaceTime 3 → ℂ} (h : Differentiable ℝ φ)
    (x : SpaceTime 3) (μ : Fin 1 ⊕ Fin 3) :
    _root_.deriv (coordinateProfile φ x μ) = coordinateProfile (deriv μ φ) x μ := by
  funext t
  have hl := ((hasDerivAt_id' t).smul_const (Lorentz.Vector.basis (d := 3) μ)).const_add x
  rw [one_smul] at hl
  exact ((h _).hasFDerivAt.comp_hasDerivAt t hl).deriv

end SpaceTime
