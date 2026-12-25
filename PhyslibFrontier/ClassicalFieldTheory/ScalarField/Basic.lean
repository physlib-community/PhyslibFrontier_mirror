/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Physlib.SpaceAndTime.Space.Module
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Distribution.SchwartzSpace
/-!

# The symplectic form of a real scalar field

## i. Overview

At a fixed time, the state of a real scalar field is given by the field `φ` and its canonical
momentum `π`. Both are functions on space. The value of a field at a single point is too singular in
quantum field theory. So one averages the field and the momentum over space with smooth weights
`f` and `g`, and works with `∫ f φ + ∫ g π`. This is called smearing. The weights are called test
functions.

A pair `x = (f, g)` of test functions plays the role of the coefficient vector `(a, b)` of a linear
observable `a·q + b·p` of a particle. The dot product of two vectors becomes an integral over space.
So the standard symplectic form of a particle (`Space.symplecticForm`) becomes
`ω((f, g), (f', g')) = ∫ f g' - ∫ g f'`.

This form appears in the classical and in the quantum theory. In the classical theory it is the
Poisson bracket of two smeared fields (`ScalarField.poissonBracket_smearedField`). In the quantum
theory it is their commutator divided by `iℏ`. With the test functions removed, the commutator is
the equal-time commutation relation `[φ(r), π(r')] = iℏδ(r - r')`.

The test functions here are the real Schwartz functions on `Space d`, which are smooth.

## ii. Key results

- `ScalarField.symplecticForm` : the symplectic form on pairs of test functions.
- `ScalarField.symplecticForm_apply` : its value `∫ f g' - ∫ g f'`.
- `ScalarField.symplecticForm_isAlt`, `ScalarField.symplecticForm_nondegenerate` : it is
  antisymmetric and nondegenerate.

## iii. Table of contents

- A. The symplectic form

## iv. References

* C. J. Fewster and K. Rejzner, Algebraic Quantum Field Theory -- an introduction, Section 3,
  equation (6) (the equal-time commutation relations of the free scalar field, with `ℏ = 1`),
  https://ar5iv.labs.arxiv.org/html/1904.04051#S3.E6. [ref: fewster_rejzner_2019]
* Wikipedia contributors, Canonical quantization, section Real scalar field (the field, its
  canonical momentum and their equal-time commutation relations).
  <https://en.wikipedia.org/wiki/Canonical_quantization#Real_scalar_field>.
  [ref: wikipedia_canonical_quantization]

-/

@[expose] public section

namespace ScalarField

open MeasureTheory
open scoped InnerProductSpace SchwartzMap

/-!

## A. The symplectic form

-/

/-- The symplectic form of a real scalar field in `d` space dimensions,
`ω((f, g), (f', g')) = ∫ f g' - ∫ g f'`. In a pair `(f, g)` of test functions, `f` smears the field
and `g` smears its canonical momentum. -/
noncomputable def symplecticForm (d : ℕ) :
    LinearMap.BilinForm ℝ (𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) :=
  let toL2 := (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Space d))).toLinearMap
  (innerₗ (Space d →₂[volume] ℝ)).compl₁₂ (toL2 ∘ₗ LinearMap.fst ℝ _ _)
      (toL2 ∘ₗ LinearMap.snd ℝ _ _) -
    (innerₗ (Space d →₂[volume] ℝ)).compl₁₂ (toL2 ∘ₗ LinearMap.snd ℝ _ _)
      (toL2 ∘ₗ LinearMap.fst ℝ _ _)

variable {d : ℕ}

/-- The symplectic form of a scalar field, written with the inner product `⟪f, g⟫ = ∫ f g` of
square-integrable functions on space. -/
lemma symplecticForm_eq_inner (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) :
    symplecticForm d x y =
      ⟪x.1.toLp 2, y.2.toLp 2 volume⟫_ℝ - ⟪x.2.toLp 2, y.1.toLp 2 volume⟫_ℝ :=
  rfl

/-- The symplectic form of two pairs of test functions `x = (f, g)` and `y = (f', g')` is
`∫ f g' - ∫ g f'`. -/
lemma symplecticForm_apply (x y : 𝓢(Space d, ℝ) × 𝓢(Space d, ℝ)) :
    symplecticForm d x y = (∫ r, x.1 r * y.2 r) - ∫ r, x.2 r * y.1 r := by
  rw [symplecticForm_eq_inner, SchwartzMap.inner_toL2_eq_integral_inner,
    SchwartzMap.inner_toL2_eq_integral_inner]
  congr 1 <;> refine integral_congr_ae ?_
  · filter_upwards [y.2.coeFn_toLp two_ne_zero volume] with r hr
    simp [hr, mul_comm]
  · filter_upwards [y.1.coeFn_toLp two_ne_zero volume] with r hr
    simp [hr, mul_comm]

/-- The symplectic form of a scalar field is antisymmetric. -/
lemma symplecticForm_isAlt (d : ℕ) : (symplecticForm d).IsAlt := fun x => by
  simp [symplecticForm_apply, mul_comm]

/-- The symplectic form of a scalar field is nondegenerate. So every nonzero smeared field fails to
commute with some other smeared field in the quantum theory. -/
lemma symplecticForm_nondegenerate (d : ℕ) : (symplecticForm d).Nondegenerate := by
  have hz : (0 : 𝓢(Space d, ℝ)).toLp 2 volume = 0 :=
    map_zero (SchwartzMap.toLpCLM ℝ ℝ 2 (volume : Measure (Space d)))
  have h₀ (f : 𝓢(Space d, ℝ)) (h : ⟪f.toLp 2, f.toLp 2 volume⟫_ℝ = 0) : f = 0 :=
    SchwartzMap.injective_toLp two_ne_zero (volume : Measure (Space d))
      ((inner_self_eq_zero.1 h).trans hz.symm)
  refine ⟨fun x h => Prod.ext (h₀ _ ?_) (h₀ _ ?_), fun x h => Prod.ext (h₀ _ ?_) (h₀ _ ?_)⟩
  · simpa [symplecticForm_eq_inner, hz] using h (0, x.1)
  · simpa [symplecticForm_eq_inner, hz] using h (x.2, 0)
  · simpa [symplecticForm_eq_inner, hz] using h (0, x.1)
  · simpa [symplecticForm_eq_inner, hz] using h (x.2, 0)

end ScalarField
