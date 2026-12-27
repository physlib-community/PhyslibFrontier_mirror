/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.BosonicMode.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
/-!

# Bogoliubov transformations of a bosonic mode

## i. Overview

A Bogoliubov transformation of a bosonic mode with annihilation operator `a` defines the new
operators `b = α a + β a†` and `b† = β̄ a + ᾱ a†`. Here `α` is the `annihilationCoefficient` and
`β` the `creationCoefficient`. They are complex numbers with `|α|² - |β|² = 1`. This condition makes
`b` and `b†` a bosonic mode again, so `[b, b†] = 1`.

The two modes disagree about which state is empty. The vacuum of the mode `a` contains on average
`|β|²` quanta of the mode `b`.

This is how a black hole radiates. There `|β|² / |α|² = e^{-2πω/κ}`, with `ω` the frequency of the
mode and `κ` the surface gravity of the horizon. The number of `b`-quanta is then the Planck
distribution `1 / (e^{2πω/κ} - 1)` at the temperature `κ / 2π`. We use units with `ℏ = k_B = 1`.

## ii. Key results

- `BogoliubovTransformation` : the coefficients `α`, `β` of `a` and `a†` in `b`, with
  `|α|² - |β|² = 1`.
- `BogoliubovTransformation.transform` : the mode `b`, `b†`, which satisfies `[b, b†] = 1`.
- `BogoliubovTransformation.inner_numberOperator_transform` : `⟨Ω, b† b Ω⟩ = |β|²` in a vacuum `Ω`
  of the mode `a`.
- `BogoliubovTransformation.norm_creationCoefficient_sq_eq_one_div_exp_sub_one` :
  if `|β|² / |α|² = e^{-2πω/κ}` then
  `|β|² = 1 / (e^{2πω/κ} - 1)`.

## iii. Table of contents

- A. Bogoliubov transformations
- B. The transformed mode
- C. The quanta in the vacuum
- D. The thermal spectrum

## iv. References

* T. Jacobson, Introduction to Quantum Fields in Curved Spacetime and the Hawking Effect,
  Section 5.1, equations (5.4), (5.7) and (5.8). These give the Bogoliubov transformation and the
  number of quanta in the vacuum. Jacobson writes `-β̄` where we write `β`.
  https://ar5iv.labs.arxiv.org/html/gr-qc/0308048#S5.SS1. [ref: jacobson2003_hawking]
* T. Jacobson, Introduction to Quantum Fields in Curved Spacetime and the Hawking Effect,
  Section 6.2.2, equation (6.25) (the thermal spectrum of a black hole).
  https://ar5iv.labs.arxiv.org/html/gr-qc/0308048#S6.SS2.SSS2. [ref: jacobson2003_hawking]

-/

@[expose] public section

namespace QuantumMechanics

open Complex ComplexConjugate Real
open scoped InnerProductSpace

/-!

## A. Bogoliubov transformations

-/

/-- A Bogoliubov transformation of a single bosonic mode, `b = α a + β a†`, with complex
coefficients `α` of `a` and `β` of `a†` satisfying `|α|² - |β|² = 1`. -/
structure BogoliubovTransformation where
  /-- The coefficient `α` of the annihilation operator `a` in `b`. -/
  annihilationCoefficient : ℂ
  /-- The coefficient `β` of the creation operator `a†` in `b`. -/
  creationCoefficient : ℂ
  /-- The condition `|α|² - |β|² = 1`, which preserves the commutation relation. -/
  norm_annihilationCoefficient_sq_sub_norm_creationCoefficient_sq_eq_one :
    ‖annihilationCoefficient‖ ^ 2 - ‖creationCoefficient‖ ^ 2 = 1

namespace BogoliubovTransformation

variable (T : BogoliubovTransformation)
  {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D]

/-!

## B. The transformed mode

-/

/-- The bosonic mode with annihilation operator `b = α a + β a†` and creation operator
`b† = β̄ a + ᾱ a†`. In particular `b†` is the adjoint of `b` and `[b, b†] = 1`. -/
def transform (m : BosonicMode D) : BosonicMode D where
  annihilation := T.annihilationCoefficient • m.annihilation + T.creationCoefficient • m.creation
  creation := conj T.creationCoefficient • m.annihilation +
    conj T.annihilationCoefficient • m.creation
  inner_annihilation_left' ψ φ := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, m.inner_annihilation_left, m.inner_creation_left]
    ring
  commutation_relation' := by
    have h : T.annihilationCoefficient * conj T.annihilationCoefficient -
        T.creationCoefficient * conj T.creationCoefficient = 1 := by
      rw [mul_conj', mul_conj']
      exact_mod_cast T.norm_annihilationCoefficient_sq_sub_norm_creationCoefficient_sq_eq_one
    trans (T.annihilationCoefficient * conj T.annihilationCoefficient -
        T.creationCoefficient * conj T.creationCoefficient) •
      (m.annihilation * m.creation - m.creation * m.annihilation)
    · simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm]
      module
    · rw [h, one_smul, m.commutation_relation]

lemma transform_annihilation (m : BosonicMode D) :
    (T.transform m).annihilation =
      T.annihilationCoefficient • m.annihilation + T.creationCoefficient • m.creation := rfl

lemma transform_creation (m : BosonicMode D) :
    (T.transform m).creation = conj T.creationCoefficient • m.annihilation +
      conj T.annihilationCoefficient • m.creation := rfl

/-!

## C. The quanta in the vacuum

-/

/-- The vacuum of the mode `a` contains on average `|β|²` quanta of the mode `b`,
`⟨Ω, b† b Ω⟩ = |β|²` for a vacuum `Ω`. -/
lemma inner_numberOperator_transform {m : BosonicMode D} {Ω : D} (h : m.IsVacuum Ω) :
    ⟪Ω, (T.transform m).numberOperator Ω⟫_ℂ = (‖T.creationCoefficient‖ : ℂ) ^ 2 := by
  simp [BosonicMode.inner_numberOperator, transform_annihilation, h.annihilation_eq_zero,
    norm_smul, h.norm_creation_eq_one]

/-!

## D. The thermal spectrum

-/

/-- If `|β|² / |α|² = e^{-2πω/κ}`, then `|β|²` is the Planck distribution `1 / (e^{2πω/κ} - 1)` of
a mode of frequency `ω` at the temperature `κ / 2π`, in units with `ℏ = k_B = 1`. -/
lemma norm_creationCoefficient_sq_eq_one_div_exp_sub_one {ω κ : ℝ}
    (h : ‖T.creationCoefficient‖ ^ 2 / ‖T.annihilationCoefficient‖ ^ 2 =
      rexp (-(2 * π * ω / κ))) :
    ‖T.creationCoefficient‖ ^ 2 = 1 / (rexp (2 * π * ω / κ) - 1) := by
  have hα : ‖T.annihilationCoefficient‖ ^ 2 = 1 + ‖T.creationCoefficient‖ ^ 2 := by
    linarith [T.norm_annihilationCoefficient_sq_sub_norm_creationCoefficient_sq_eq_one]
  rw [hα, Real.exp_neg, div_eq_iff (by positivity), eq_inv_mul_iff_mul_eq₀ (Real.exp_ne_zero _)]
    at h
  have h' : ‖T.creationCoefficient‖ ^ 2 * (rexp (2 * π * ω / κ) - 1) = 1 := by linear_combination h
  exact (eq_div_iff (right_ne_zero_of_mul_eq_one h')).2 h'

/-- If `|β|² / |α|² = e^{-2πω/κ}`, then the number of `b`-quanta of frequency `ω` in the vacuum of
the mode `a` is thermal, with the temperature `κ / 2π`. -/
lemma inner_numberOperator_transform_eq_one_div_exp_sub_one {m : BosonicMode D} {Ω : D}
    (hΩ : m.IsVacuum Ω) {ω κ : ℝ}
    (h : ‖T.creationCoefficient‖ ^ 2 / ‖T.annihilationCoefficient‖ ^ 2 =
      rexp (-(2 * π * ω / κ))) :
    ⟪Ω, (T.transform m).numberOperator Ω⟫_ℂ = 1 / (rexp (2 * π * ω / κ) - 1) := by
  rw [T.inner_numberOperator_transform hΩ]
  exact_mod_cast T.norm_creationCoefficient_sq_eq_one_div_exp_sub_one h

end BogoliubovTransformation

end QuantumMechanics
