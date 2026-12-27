/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import PhyslibFrontier.Cosmology.SingleFieldInflation.IsEndOfInflation
public import PhyslibFrontier.Cosmology.SingleFieldInflation.NumberOfEFolds
public import PhyslibFrontier.Cosmology.SingleFieldInflation.SpectralIndex
/-!

# Monomial inflation

## i. Overview

In monomial inflation the potential of the inflaton is a single power of the field, `V(φ) = c φ^p`,
with a constant `c`. The power `p` is a real number. The slow-roll parameters at a positive field
value `φ` are `ε = p²M²/(2φ²)` and `η = p(p - 1)M²/φ²`, with `M` the reduced Planck mass.

For `p > 0` inflation ends at `φ = pM/√2`. The number of e-folds from the end of inflation to the
field value `φ` is then `N = φ²/(2pM²) - p/4`. Written in terms of this number the slow-roll
parameters are `ε = p/(4N + p)` and `η = 2(p - 1)/(4N + p)`. So the spectral index
`n_s = 1 - 2(p + 2)/(4N + p)` and the tensor-to-scalar ratio `r = 16p/(4N + p)` depend only on `p`
and `N`. The constant `c` drops out of all these results.

## ii. Key results

- `Cosmology.SingleFieldInflation.monomial` : inflation with the potential `V(φ) = c φ^p`.
- `Cosmology.SingleFieldInflation.isEndOfInflation_monomial_iff` : inflation ends at
  `φ = pM/√2`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.numberOfEFolds_monomial` :
  `N = φ²/(2pM²) - p/4`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.slowRollEpsilon_monomial_eq_numberOfEFolds` :
  `ε = p/(4N + p)`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.slowRollEta_monomial_eq_numberOfEFolds` :
  `η = 2(p - 1)/(4N + p)`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.spectralIndex_monomial` :
  `n_s = 1 - 2(p + 2)/(4N + p)`.
- `Cosmology.SingleFieldInflation.IsEndOfInflation.tensorToScalarRatio_monomial` :
  `r = 16p/(4N + p)`.

## iii. Table of contents

- A. The monomial potential
- B. The slow-roll parameters
- C. The end of inflation
- D. The number of e-folds
- E. The predictions in terms of the number of e-folds

## iv. References

* D. Baumann, TASI Lectures on Inflation, Section 6.5.1, equation (97) (the monomial potential of
  large-field inflation).
  <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.E97>. [ref: baumann_2009_tasi]
* D. Baumann, TASI Lectures on Inflation, Section 6.2, equations (74), (75), (81) and (82) (the
  slow-roll parameters, the end of inflation and the number of e-folds, from which the formulas
  here follow). <https://ar5iv.labs.arxiv.org/html/0907.5424#S6.SS2>. [ref: baumann_2009_tasi]
* Planck Collaboration, Planck 2013 results. XXII. Constraints on inflation, Astron. Astrophys.
  571 (2014), A22, Section 4.2, equation (34) (the power-law potential, with its spectral index and
  tensor-to-scalar ratio in terms of the number of e-folds).
  <https://ar5iv.labs.arxiv.org/html/1303.5082#S4.SS2>. [ref: planck_2013_inflation]

-/

@[expose] public section

noncomputable section

namespace Cosmology.SingleFieldInflation

open Set
open scoped Topology

/-!

## A. The monomial potential

-/

/-- Monomial inflation, with the potential `V(φ) = c φ^p` and the reduced Planck mass `M`. The
  constant `c` sets the height of the potential and the power `p` sets its shape. This is the
  potential in equation (97) of Baumann. -/
def monomial (c p M : ℝ) (hM : 0 < M) : SingleFieldInflation where
  potential φ := c * φ ^ p
  reducedPlanckMass := M
  reducedPlanckMass_pos := hM

variable {c p M φ : ℝ} (hM : 0 < M)

/-- The potential of monomial inflation is `V(φ) = c φ^p`, with `c` a constant, `p` the power and
  `φ` the field value. -/
lemma potential_monomial (φ : ℝ) : (monomial c p M hM).potential φ = c * φ ^ p := rfl

/-- The reduced Planck mass of monomial inflation is the given mass `M`. -/
@[simp]
lemma reducedPlanckMass_monomial : (monomial c p M hM).reducedPlanckMass = M := rfl

/-- The slope of the potential `V(φ) = c φ^p` is `V'(φ) = c p φ^(p - 1)`, with `c` a constant,
  `p` the power and `φ` a nonzero field value. -/
lemma deriv_potential_monomial (hφ : φ ≠ 0) :
    deriv (monomial c p M hM).potential φ = c * p * φ ^ (p - 1) := by
  refine ((Real.hasDerivAt_rpow_const (Or.inl hφ)).const_mul c).deriv.trans ?_
  ring

/-- The curvature of the potential `V(φ) = c φ^p` is `V''(φ) = c p (p - 1) φ^(p - 2)`, with `c` a
  constant, `p` the power and `φ` a nonzero field value. -/
lemma deriv_deriv_potential_monomial (hφ : φ ≠ 0) :
    deriv (deriv (monomial c p M hM).potential) φ = c * p * (p - 1) * φ ^ (p - 2) := by
  have h : deriv (monomial c p M hM).potential =ᶠ[𝓝 φ] fun x => c * p * x ^ (p - 1) := by
    filter_upwards [isOpen_ne.mem_nhds hφ] with x hx using deriv_potential_monomial hM hx
  rw [h.deriv_eq]
  refine ((Real.hasDerivAt_rpow_const (Or.inl hφ)).const_mul (c * p)).deriv.trans ?_
  rw [sub_sub, one_add_one_eq_two]
  ring

/-!

## B. The slow-roll parameters

-/

/-- The slow-roll parameter `ε` of monomial inflation is `p²M²/(2φ²)`, with `p` the power in the
  potential, `M` the reduced Planck mass and `φ` a positive field value. -/
lemma slowRollEpsilon_monomial (hc : c ≠ 0) (hφ : 0 < φ) :
    (monomial c p M hM).slowRollEpsilon φ = p ^ 2 * M ^ 2 / (2 * φ ^ 2) := by
  have h := (Real.rpow_pos_of_pos hφ p).ne'
  rw [slowRollEpsilon_eq, deriv_potential_monomial hM hφ.ne', potential_monomial,
    reducedPlanckMass_monomial, Real.rpow_sub_one hφ.ne']
  field_simp

/-- The slow-roll parameter `η` of monomial inflation is `p(p - 1)M²/φ²`, with `p` the power in the
  potential, `M` the reduced Planck mass and `φ` a positive field value. -/
lemma slowRollEta_monomial (hc : c ≠ 0) (hφ : 0 < φ) :
    (monomial c p M hM).slowRollEta φ = p * (p - 1) * M ^ 2 / φ ^ 2 := by
  have h := (Real.rpow_pos_of_pos hφ p).ne'
  rw [slowRollEta_eq, deriv_deriv_potential_monomial hM hφ.ne', potential_monomial,
    reducedPlanckMass_monomial, Real.rpow_sub hφ, Real.rpow_two]
  field_simp

/-- At a positive field value `φ` of monomial inflation the slow-roll parameters obey
  `η = (2(p - 1)/p) ε`, with `p` the power in the potential. -/
lemma slowRollEta_monomial_eq_slowRollEpsilon (hc : c ≠ 0) (hp : p ≠ 0) (hφ : 0 < φ) :
    (monomial c p M hM).slowRollEta φ =
      2 * (p - 1) / p * (monomial c p M hM).slowRollEpsilon φ := by
  rw [slowRollEta_monomial hM hc hφ, slowRollEpsilon_monomial hM hc hφ]
  field_simp

/-!

## C. The end of inflation

-/

/-- Monomial inflation ends at a positive field value `φ` exactly when `φ² = p²M²/2`, with `p` the
  power in the potential and `M` the reduced Planck mass. -/
lemma isEndOfInflation_monomial_iff_sq (hc : c ≠ 0) (hφ : 0 < φ) :
    (monomial c p M hM).IsEndOfInflation φ ↔ φ ^ 2 = p ^ 2 * M ^ 2 / 2 := by
  rw [isEndOfInflation_iff, slowRollEpsilon_monomial hM hc hφ,
    div_eq_one_iff_eq (by positivity)]
  constructor <;> intro h <;> linarith

/-- For a positive power `p` in the potential, monomial inflation ends at a positive field value
  `φ` exactly when `φ = pM/√2`, with `M` the reduced Planck mass. -/
lemma isEndOfInflation_monomial_iff (hc : c ≠ 0) (hp : 0 < p) (hφ : 0 < φ) :
    (monomial c p M hM).IsEndOfInflation φ ↔ φ = p * M / √2 := by
  rw [isEndOfInflation_monomial_iff_sq hM hc hφ, ← sq_eq_sq₀ hφ.le (by positivity), div_pow,
    mul_pow, Real.sq_sqrt zero_le_two]

/-!

## D. The number of e-folds

-/

/-- The number of e-folds of monomial inflation between the positive field values `φ₀` and `φ` is
  `(φ² - φ₀²)/(2pM²)`, with `p` the power in the potential and `M` the reduced Planck mass. -/
lemma numberOfEFolds_monomial {φ₀ : ℝ} (hc : c ≠ 0) (hp : p ≠ 0) (hφ₀ : 0 < φ₀) (hφ : 0 < φ) :
    (monomial c p M hM).numberOfEFolds φ₀ φ = (φ ^ 2 - φ₀ ^ 2) / (2 * p * M ^ 2) := by
  have hM' := hM.ne'
  have h : EqOn (fun x => (monomial c p M hM).potential x /
      ((monomial c p M hM).reducedPlanckMass ^ 2 * deriv (monomial c p M hM).potential x))
      (fun x => 1 / (p * M ^ 2) * x) (uIcc φ₀ φ) := by
    intro x hx
    have hx₀ : 0 < x := (lt_min hφ₀ hφ).trans_le hx.1
    have hxp := (Real.rpow_pos_of_pos hx₀ p).ne'
    simp only [deriv_potential_monomial hM hx₀.ne', potential_monomial,
      reducedPlanckMass_monomial, Real.rpow_sub_one hx₀.ne']
    field_simp
  rw [numberOfEFolds_eq_integral, intervalIntegral.integral_congr h,
    intervalIntegral.integral_const_mul, integral_id]
  field_simp

variable {φEnd : ℝ}

/-- For a positive power `p`, the number of e-folds of monomial inflation from its end at `φEnd` to
  the field value `φ` is `N = φ²/(2pM²) - p/4`, with `M` the reduced Planck mass. -/
lemma IsEndOfInflation.numberOfEFolds_monomial (hc : c ≠ 0) (hp : 0 < p) (hφEnd : 0 < φEnd)
    (hEnd : (monomial c p M hM).IsEndOfInflation φEnd) (hφ : 0 < φ) :
    (monomial c p M hM).numberOfEFolds φEnd φ = φ ^ 2 / (2 * p * M ^ 2) - p / 4 := by
  have hM' := hM.ne'
  rw [Cosmology.SingleFieldInflation.numberOfEFolds_monomial hM hc hp.ne' hφEnd hφ,
    (isEndOfInflation_monomial_iff_sq hM hc hφEnd).mp hEnd]
  field_simp
  ring

/-!

## E. The predictions in terms of the number of e-folds

-/

/-- The slow-roll parameter `ε` of monomial inflation is `p/(4N + p)`, with `p` the power in the
  potential and `N` the number of e-folds from the end of inflation at `φEnd` to the field value
  `φ`. -/
lemma IsEndOfInflation.slowRollEpsilon_monomial_eq_numberOfEFolds (hc : c ≠ 0) (hp : 0 < p)
    (hφEnd : 0 < φEnd) (hEnd : (monomial c p M hM).IsEndOfInflation φEnd) (hφ : 0 < φ) :
    (monomial c p M hM).slowRollEpsilon φ =
      p / (4 * (monomial c p M hM).numberOfEFolds φEnd φ + p) := by
  have hM' := hM.ne'
  have hp' := hp.ne'
  have h : 4 * (monomial c p M hM).numberOfEFolds φEnd φ + p = 2 * φ ^ 2 / (p * M ^ 2) := by
    rw [hEnd.numberOfEFolds_monomial hM hc hp hφEnd hφ]
    field_simp
    ring
  rw [h, slowRollEpsilon_monomial hM hc hφ]
  field_simp

/-- The slow-roll parameter `η` of monomial inflation is `2(p - 1)/(4N + p)`, with `p` the power in
  the potential and `N` the number of e-folds from the end of inflation at `φEnd` to the field value
  `φ`. -/
lemma IsEndOfInflation.slowRollEta_monomial_eq_numberOfEFolds (hc : c ≠ 0) (hp : 0 < p)
    (hφEnd : 0 < φEnd) (hEnd : (monomial c p M hM).IsEndOfInflation φEnd) (hφ : 0 < φ) :
    (monomial c p M hM).slowRollEta φ =
      2 * (p - 1) / (4 * (monomial c p M hM).numberOfEFolds φEnd φ + p) := by
  have hp' := hp.ne'
  rw [slowRollEta_monomial_eq_slowRollEpsilon hM hc hp' hφ,
    hEnd.slowRollEpsilon_monomial_eq_numberOfEFolds hM hc hp hφEnd hφ]
  field_simp

/-- The spectral index of monomial inflation is `n_s = 1 - 2(p + 2)/(4N + p)`, with `p` the power
  in the potential and `N` the number of e-folds from the end of inflation at `φEnd` to the field
  value `φ`. -/
lemma IsEndOfInflation.spectralIndex_monomial (hc : c ≠ 0) (hp : 0 < p) (hφEnd : 0 < φEnd)
    (hEnd : (monomial c p M hM).IsEndOfInflation φEnd) (hφ : 0 < φ) :
    (monomial c p M hM).spectralIndex φ =
      1 - 2 * (p + 2) / (4 * (monomial c p M hM).numberOfEFolds φEnd φ + p) := by
  rw [spectralIndex_eq, hEnd.slowRollEpsilon_monomial_eq_numberOfEFolds hM hc hp hφEnd hφ,
    hEnd.slowRollEta_monomial_eq_numberOfEFolds hM hc hp hφEnd hφ]
  ring

/-- The tensor-to-scalar ratio of monomial inflation is `r = 16p/(4N + p)`, with `p` the power in
  the potential and `N` the number of e-folds from the end of inflation at `φEnd` to the field value
  `φ`. -/
lemma IsEndOfInflation.tensorToScalarRatio_monomial (hc : c ≠ 0) (hp : 0 < p)
    (hφEnd : 0 < φEnd) (hEnd : (monomial c p M hM).IsEndOfInflation φEnd) (hφ : 0 < φ) :
    (monomial c p M hM).tensorToScalarRatio φ =
      16 * p / (4 * (monomial c p M hM).numberOfEFolds φEnd φ + p) := by
  rw [tensorToScalarRatio_eq,
    hEnd.slowRollEpsilon_monomial_eq_numberOfEFolds hM hc hp hφEnd hφ, mul_div_assoc]

end Cosmology.SingleFieldInflation
