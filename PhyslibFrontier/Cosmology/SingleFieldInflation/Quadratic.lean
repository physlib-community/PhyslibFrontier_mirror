/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhyslibFrontier.Cosmology.SingleFieldInflation.Monomial
/-!

# Quadratic inflation

## i. Overview

In quadratic inflation the inflaton is a free field of mass `m`, with the potential `V(φ) = ½m²φ²`.
It is the case `p = 2` of monomial inflation.
Its two slow-roll parameters are equal, `ε = η = 2M²/φ²`, with `M` the reduced Planck mass.
Inflation takes place at field values `|φ| > √2 M` and ends at `φ = ±√2 M`.

The number of e-folds from the end of inflation to the field value `φ` is `N = φ²/(4M²) - 1/2`. The
spectral index `n_s = 1 - 4/(2N + 1)` and the tensor-to-scalar ratio `r = 16/(2N + 1)` depend only
on this number. The mass `m` drops out of all these results.

## ii. Key results

- `Cosmology.SingleFieldInflation.quadratic` : inflation with the potential `V(φ) = ½m²φ²`.
- `Cosmology.SingleFieldInflation.quadratic_eq_monomial` : it is monomial inflation with `p = 2`.
- `Cosmology.SingleFieldInflation.slowRollEpsilon_quadratic`,
  `Cosmology.SingleFieldInflation.slowRollEta_quadratic` : the slow-roll parameters are
  `ε = η = 2M²/φ²`.
- `Cosmology.SingleFieldInflation.isEndOfInflation_quadratic_iff` : inflation ends at
  `φ = ±√2 M`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.numberOfEFolds_quadratic` :
  `N = φ²/(4M²) - 1/2`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.spectralIndex_quadratic` :
  `n_s = 1 - 4/(2N + 1)`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.tensorToScalarRatio_quadratic` :
  `r = 16/(2N + 1)`.

## iii. Table of contents

- A. The quadratic potential
- B. The slow-roll parameters
- C. The end of inflation
- D. The number of e-folds
- E. The spectral index and the tensor-to-scalar ratio

## iv. References

* D. Baumann, TASI Lectures on Inflation, Section 6.3, equations (86) to (89) (the quadratic
  potential, its slow-roll parameters, the end of inflation and the number of e-folds).
  <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.SS3>. [ref: baumann_2009_tasi]
* D. Baumann, TASI Lectures on Inflation, Section 13, equations (225), (232) and (234) (the
  general formulas for `r` and `n_s` used in part E).
  <https://ar5iv.labs.arxiv.org/html/0907.5424#S13>. [ref: baumann_2009_tasi]
* A. Linde, Inflationary Cosmology, Lect. Notes Phys. 738 (2008), 1–54, Section 2.1 (chaotic
  inflation with the quadratic potential). <https://ar5iv.labs.arxiv.org/html/0705.0164#S2.SS1>.
  [ref: linde_2008]
* A. D. Linde, Chaotic inflation, Phys. Lett. B 129 (1983), 177–181 (the proposal of chaotic
  inflation). <https://doi.org/10.1016/0370-2693(83)90837-7>. [ref: linde_1983]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

/-!

## A. The quadratic potential

-/

/-- Quadratic inflation, with the potential `V(φ) = ½m²φ²` of a free inflaton of mass `m` and the
  reduced Planck mass `M`. This is the potential in equation (86) of Baumann. -/
def quadratic (m M : ℝ) (hM : 0 < M) : SingleFieldInflation where
  potential φ := 1 / 2 * m ^ 2 * φ ^ 2
  reducedPlanckMass := M
  reducedPlanckMass_pos := hM

variable {m M : ℝ} (hM : 0 < M)

/-- The potential of quadratic inflation is `V(φ) = ½m²φ²`, with `m` the mass of the inflaton and
  `φ` the field value. -/
lemma potential_quadratic (φ : ℝ) :
    (quadratic m M hM).potential φ = 1 / 2 * m ^ 2 * φ ^ 2 := rfl

/-- Quadratic inflation is monomial inflation with the power `p = 2` and the constant `c = m²/2`,
  with `m` the mass of the inflaton. -/
lemma quadratic_eq_monomial : quadratic m M hM = monomial (m ^ 2 / 2) 2 M hM := by
  refine congrArg (SingleFieldInflation.mk · M hM) (funext fun φ => ?_)
  rw [Real.rpow_two]
  ring

/-- The reduced Planck mass of quadratic inflation is the given mass `M`. -/
@[simp]
lemma reducedPlanckMass_quadratic : (quadratic m M hM).reducedPlanckMass = M := rfl

/-- The slope of the potential of quadratic inflation is `V'(φ) = m²φ`, with `m` the mass of the
  inflaton and `φ` the field value. -/
lemma deriv_potential_quadratic :
    deriv (quadratic m M hM).potential = fun φ => m ^ 2 * φ := by
  funext φ
  refine (((hasDerivAt_pow 2 φ).const_mul (1 / 2 * m ^ 2)).congr_deriv ?_).deriv
  norm_num
  ring

/-- The curvature of the potential of quadratic inflation is `V''(φ) = m²`, with `m` the mass of
  the inflaton. -/
lemma deriv_deriv_potential_quadratic :
    deriv (deriv (quadratic m M hM).potential) = fun _ => m ^ 2 := by
  funext φ
  simp [deriv_potential_quadratic]

/-!

## B. The slow-roll parameters

-/

/-- The slow-roll parameter `ε` of quadratic inflation is `2M²/φ²` at the field value `φ`, with `M`
  the reduced Planck mass. This is part of equation (87) of Baumann. -/
lemma slowRollEpsilon_quadratic (hm : m ≠ 0) (φ : ℝ) :
    (quadratic m M hM).slowRollEpsilon φ = 2 * M ^ 2 / φ ^ 2 := by
  rw [slowRollEpsilon_eq, deriv_potential_quadratic, potential_quadratic,
    reducedPlanckMass_quadratic]
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  · field_simp

/-- The slow-roll parameter `η` of quadratic inflation is `2M²/φ²` at the field value `φ`, with `M`
  the reduced Planck mass. This is part of equation (87) of Baumann. -/
lemma slowRollEta_quadratic (hm : m ≠ 0) (φ : ℝ) :
    (quadratic m M hM).slowRollEta φ = 2 * M ^ 2 / φ ^ 2 := by
  rw [slowRollEta_eq, deriv_deriv_potential_quadratic, potential_quadratic,
    reducedPlanckMass_quadratic]
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp
  · field_simp

/-!

## C. The end of inflation

-/

/-- Quadratic inflation ends where the field value `φ` satisfies `φ² = 2M²`, with `M` the reduced
  Planck mass. -/
lemma isEndOfInflation_quadratic_iff_sq (hm : m ≠ 0) (φ : ℝ) :
    (quadratic m M hM).IsEndOfInflation φ ↔ φ ^ 2 = 2 * M ^ 2 := by
  rw [isEndOfInflation_iff, slowRollEpsilon_quadratic hM hm]
  rcases eq_or_ne φ 0 with rfl | hφ
  · simp [hM.ne']
  · rw [div_eq_one_iff_eq (by positivity), eq_comm]

/-- Quadratic inflation ends at the field values `φ = √2 M` and `φ = -√2 M`, with `M` the
  reduced Planck mass. The positive value is in equation (88) of Baumann. -/
lemma isEndOfInflation_quadratic_iff (hm : m ≠ 0) (φ : ℝ) :
    (quadratic m M hM).IsEndOfInflation φ ↔ φ = √2 * M ∨ φ = -(√2 * M) := by
  rw [isEndOfInflation_quadratic_iff_sq hM hm, ← sq_eq_sq_iff_eq_or_eq_neg, mul_pow,
    Real.sq_sqrt zero_le_two]

/-- At a nonzero field value `φ`, the slow-roll parameter `ε` of quadratic inflation is below one
  exactly when `|φ| > √2 M`, with `M` the reduced Planck mass. -/
lemma slowRollEpsilon_quadratic_lt_one_iff (hm : m ≠ 0) {φ : ℝ} (hφ : φ ≠ 0) :
    (quadratic m M hM).slowRollEpsilon φ < 1 ↔ √2 * M < |φ| := by
  rw [slowRollEpsilon_quadratic hM hm, div_lt_one (by positivity),
    ← sq_lt_sq₀ (by positivity) (abs_nonneg φ), mul_pow, Real.sq_sqrt zero_le_two, sq_abs]

/-!

## D. The number of e-folds

-/

/-- The number of e-folds of quadratic inflation between the field values `φ₀` and `φ` is
  `(φ² - φ₀²)/(4M²)`, with `M` the reduced Planck mass. -/
lemma numberOfEFolds_quadratic (hm : m ≠ 0) (φ₀ φ : ℝ) :
    (quadratic m M hM).numberOfEFolds φ₀ φ = (φ ^ 2 - φ₀ ^ 2) / (4 * M ^ 2) := by
  have hM' := hM.ne'
  have h : ∀ x : ℝ, 1 / 2 * m ^ 2 * x ^ 2 / (M ^ 2 * (m ^ 2 * x)) = 1 / (2 * M ^ 2) * x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · field_simp
  simp only [numberOfEFolds_eq_integral, deriv_potential_quadratic, potential_quadratic,
    reducedPlanckMass_quadratic, h]
  rw [intervalIntegral.integral_const_mul, integral_id]
  field_simp
  ring

variable {φEnd : ℝ}

/-- The number of e-folds of quadratic inflation from its end, at the field value `φEnd`, to the
  field value `φ` is `N = φ²/(4M²) - 1/2`, with `M` the reduced Planck mass. This is equation (89)
  of Baumann. -/
lemma IsEndOfInflation.numberOfEFolds_quadratic (hm : m ≠ 0)
    (hEnd : (quadratic m M hM).IsEndOfInflation φEnd) (φ : ℝ) :
    (quadratic m M hM).numberOfEFolds φEnd φ = φ ^ 2 / (4 * M ^ 2) - 1 / 2 := by
  rw [Cosmology.SingleFieldInflation.numberOfEFolds_quadratic hM hm,
    (isEndOfInflation_quadratic_iff_sq hM hm φEnd).mp hEnd]
  field_simp
  ring

/-- The slow-roll parameter `ε` of quadratic inflation is `ε = 1/(2N + 1)`, with `N` the number of
  e-folds from the end of inflation, at the field value `φEnd`, to the field value `φ`. -/
lemma IsEndOfInflation.slowRollEpsilon_quadratic_eq_numberOfEFolds (hm : m ≠ 0)
    (hEnd : (quadratic m M hM).IsEndOfInflation φEnd) (φ : ℝ) :
    (quadratic m M hM).slowRollEpsilon φ =
      1 / (2 * (quadratic m M hM).numberOfEFolds φEnd φ + 1) := by
  rw [slowRollEpsilon_quadratic hM hm, hEnd.numberOfEFolds_quadratic hM hm, ← one_div_div (φ ^ 2)]
  congr 1
  ring

/-!

## E. The spectral index and the tensor-to-scalar ratio

-/

/-- The spectral index of quadratic inflation is `n_s = 1 - 4/(2N + 1)`, with `N` the number of
  e-folds from the end of inflation, at the field value `φEnd`, to the field value `φ`. -/
lemma IsEndOfInflation.spectralIndex_quadratic (hm : m ≠ 0)
    (hEnd : (quadratic m M hM).IsEndOfInflation φEnd) (φ : ℝ) :
    (quadratic m M hM).spectralIndex φ =
      1 - 4 / (2 * (quadratic m M hM).numberOfEFolds φEnd φ + 1) := by
  rw [spectralIndex_eq, slowRollEta_quadratic hM hm, ← slowRollEpsilon_quadratic hM hm,
    hEnd.slowRollEpsilon_quadratic_eq_numberOfEFolds hM hm]
  ring

/-- The tensor-to-scalar ratio of quadratic inflation is `r = 16/(2N + 1)`, with `N` the number of
  e-folds from the end of inflation, at the field value `φEnd`, to the field value `φ`. -/
lemma IsEndOfInflation.tensorToScalarRatio_quadratic (hm : m ≠ 0)
    (hEnd : (quadratic m M hM).IsEndOfInflation φEnd) (φ : ℝ) :
    (quadratic m M hM).tensorToScalarRatio φ =
      16 / (2 * (quadratic m M hM).numberOfEFolds φEnd φ + 1) := by
  rw [tensorToScalarRatio_eq, hEnd.slowRollEpsilon_quadratic_eq_numberOfEFolds hM hm]
  ring

/-- In quadratic inflation the spectral index and the tensor-to-scalar ratio satisfy
  `n_s = 1 - r/4`. -/
lemma spectralIndex_quadratic_eq_tensorToScalarRatio (hm : m ≠ 0) (φ : ℝ) :
    (quadratic m M hM).spectralIndex φ = 1 - (quadratic m M hM).tensorToScalarRatio φ / 4 := by
  rw [spectralIndex_eq, tensorToScalarRatio_eq, slowRollEta_quadratic hM hm,
    ← slowRollEpsilon_quadratic hM hm]
  ring

end Cosmology.SingleFieldInflation
