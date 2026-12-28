/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.HorizonArea
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.SchwarzschildThermodynamicConstants.Basic
/-!

# Schwarzschild black hole entropy

## i. Overview

The horizon area grows as the square of the mass. The Bekenstein–Hawking entropy is
proportional to that area. With no mass loss, the Schwarzschild remnant therefore has
more entropy than the two initial Schwarzschild black holes combined.

## ii. Key results

- `SchwarzschildThermodynamicConstants.entropy_eq_mul_sq` : entropy scales as mass squared.
- `SchwarzschildThermodynamicConstants.add_entropy_lt_entropy_add` : strict entropy gain.

## iii. Table of contents

- A. Entropy and mergers

## iv. References

* Robert M. Wald, The Thermodynamics of Black Holes, equation (9) in Planck units,
  https://arxiv.org/pdf/gr-qc/9912119#page=9. [ref: wald2001_black_holes]

-/

@[expose] public section

open Real

namespace SchwarzschildThermodynamicConstants

variable (B : SchwarzschildThermodynamicConstants)

/-!

## A. Entropy and mergers

-/

/-- The Bekenstein–Hawking entropy of a Schwarzschild black hole of mass `M`. -/
noncomputable def entropy (M : ℝ) : ℝ :=
  (B.boltzmannConstant : ℝ) * (B.speedOfLight : ℝ) ^ 3 * B.horizonArea M /
     (4 * B.gravitationalConstant * B.reducedPlanckConstant)

/-- The Bekenstein–Hawking entropy of a Schwarzschild black hole is proportional to its
horizon area. -/
lemma entropy_def (M : ℝ) :
    B.entropy M = (B.boltzmannConstant : ℝ) * (B.speedOfLight : ℝ) ^ 3 * B.horizonArea M /
      (4 * B.gravitationalConstant * B.reducedPlanckConstant) := rfl

/-- Schwarzschild entropy is proportional to the square of the mass. -/
lemma entropy_eq_mul_sq (M : ℝ) :
    B.entropy M = 4 * π * B.gravitationalConstant * (B.boltzmannConstant : ℝ) /
       (B.reducedPlanckConstant * (B.speedOfLight : ℝ)) * M ^ 2 := by
  rw [entropy_def, SchwarzschildConstants.horizonArea_def]
  field_simp [B.gravitationalConstant_pos.ne', B.speedOfLight.val_pos.ne',
    B.reducedPlanckConstant_pos.ne']
  ring

/-- The mass derivative of a Schwarzschild black hole's entropy is proportional to its mass. -/
lemma hasDerivAt_entropy (M : ℝ) :
    HasDerivAt B.entropy (8 * π * B.gravitationalConstant * M * (B.boltzmannConstant : ℝ) /
      (B.reducedPlanckConstant * (B.speedOfLight : ℝ))) M := by
  rw [show B.entropy = _ from funext B.entropy_eq_mul_sq]
  convert ((hasDerivAt_id' M).pow 2).const_mul
    (4 * π * B.gravitationalConstant * (B.boltzmannConstant : ℝ) /
      (B.reducedPlanckConstant * (B.speedOfLight : ℝ))) using 1
  ring

/-- For two Schwarzschild black holes merging into a Schwarzschild remnant without mass loss,
the entropy gain is proportional to the product of the initial masses. -/
lemma entropy_add (M₁ M₂ : ℝ) :
    B.entropy (M₁ + M₂) = B.entropy M₁ + B.entropy M₂ +
      8 * π * B.gravitationalConstant * (B.boltzmannConstant : ℝ) * M₁ * M₂ /
         (B.reducedPlanckConstant * (B.speedOfLight : ℝ)) := by
  simp only [entropy_eq_mul_sq]
  ring

/-- A Schwarzschild remnant of the combined mass has more entropy than its two positive-mass
Schwarzschild progenitors together. -/
lemma add_entropy_lt_entropy_add {M₁ M₂ : ℝ} (h₁ : 0 < M₁) (h₂ : 0 < M₂) :
    B.entropy M₁ + B.entropy M₂ < B.entropy (M₁ + M₂) := by
  rw [entropy_add, lt_add_iff_pos_right]
  have := B.gravitationalConstant_pos
  have := B.reducedPlanckConstant_pos
  have := B.speedOfLight.val_pos
  have := B.boltzmannConstant.val_pos
  positivity

end SchwarzschildThermodynamicConstants
