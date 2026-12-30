/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Fourier.LpSpace
public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.PositionMoments

/-!
# Fourier covariance of the Schrödinger representation

## i. Overview

The Fourier transform exchanges translations with phase shifts. With the Fourier kernel
`exp(-2πi r·ξ)` the transformed Weyl operator has labels `(2π p, -q/(2π))` instead of `(q, p)`.
The half-shift in the Weyl phase ensures there is no additional scalar phase.

Consequently the smooth vectors are the same in position and frequency space. In particular
the Fourier integral gives a smooth representative of the transformed state.

## ii. Key results

- `intertwining_schrodingerRepresentation_fourier` : Fourier covariance on the full Hilbert space.
- `fourier_mem_smoothVectors_schrodingerRepresentation_iff` : invariance of the smooth domain.
- `exists_contDiff_of_mem_smoothVectors_schrodingerRepresentation` : smooth wavefunctions.

## iii. Table of contents

- A. Phase-space coordinates
- B. Fourier covariance
- C. Smooth vectors in frequency space

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.WeylSystem

open MeasureTheory Complex FourierTransform SpaceDHilbertSpace
open scoped InnerProductSpace Real

variable {n : ℕ} {ψ : SpaceDHilbertSpace n}

/-!

## A. Phase-space coordinates

-/

/-- The exchange of phase-space coordinates induced by the Fourier transform with frequencies
measured in cycles per unit length. -/
def fourierPhaseSpaceEquiv (n : ℕ) : (Space n × Space n) ≃ₗ[ℝ] Space n × Space n where
  toFun x := ((2 * π) • x.2, -(2 * π)⁻¹ • x.1)
  invFun x := (-(2 * π) • x.2, (2 * π)⁻¹ • x.1)
  left_inv x := by simp [smul_smul, -mul_inv_rev, Real.pi_ne_zero]
  right_inv x := by simp [smul_smul, -mul_inv_rev, Real.pi_ne_zero]
  map_add' x y := by simp [smul_add]
  map_smul' t x := by simp [smul_comm t]

lemma fourierPhaseSpaceEquiv_apply (x : Space n × Space n) :
    fourierPhaseSpaceEquiv n x = ((2 * π) • x.2, -(2 * π)⁻¹ • x.1) := rfl

/-- The Fourier coordinate exchange preserves the canonical symplectic form. -/
lemma symplecticForm_fourierPhaseSpaceEquiv (x y : Space n × Space n) :
    Space.symplecticForm n (fourierPhaseSpaceEquiv n x) (fourierPhaseSpaceEquiv n y) =
      Space.symplecticForm n x y := by
  simp only [fourierPhaseSpaceEquiv_apply, Space.symplecticForm_apply, real_inner_smul_left,
    real_inner_smul_right]
  field_simp
  ring

/-!

## B. Fourier covariance

-/

lemma fourier_weylOperator_apply (x : Space n × Space n) (ψ : SpaceDHilbertSpace n)
    (ξ : Space n) :
    𝓕 (⇑(weylOperator x ψ)) ξ =
      cexp (⟪(2 * π) • x.2, ξ + (1 / 2 : ℝ) • (-(2 * π)⁻¹ • x.1)⟫_ℝ * I) *
        𝓕 (⇑ψ) (ξ + -(2 * π)⁻¹ • x.1) := by
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
  conv_rhs => rw [← integral_add_right_eq_self _ x.2]
  refine integral_congr_ae ?_
  filter_upwards [weylOperator_apply_ae x ψ] with r hr
  simp only [hr, smul_eq_mul, ← mul_assoc, ← exp_add]
  congr 2
  simp only [inner_add_right, inner_add_left, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm r x.1, real_inner_comm x.2 x.1]
  push_cast
  field_simp
  ring

lemma fourier_weylOperator_of_mem_smoothVectors (x : Space n × Space n)
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) :
    𝓕 (weylOperator x ψ) = weylOperator (fourierPhaseSpaceEquiv n x) (𝓕 ψ) := by
  have hx := (schrodingerRepresentation n).apply_mem_smoothVectors x hψ
  rw [schrodingerRepresentation_apply] at hx
  apply Lp.ext
  refine (Lp.fourier_ae_eq (integrable_of_mem_smoothVectors_schrodingerRepresentation hx)).trans ?_
  rw [fourierPhaseSpaceEquiv_apply]
  refine Filter.EventuallyEq.trans ?_ (weylOperator_apply_ae _ _).symm
  have ht := (measurePreserving_add_right volume (-(2 * π)⁻¹ • x.1)).quasiMeasurePreserving
  filter_upwards [ht.ae_eq_comp (Lp.fourier_ae_eq
    (integrable_of_mem_smoothVectors_schrodingerRepresentation hψ))] with ξ hξ
  simp only [Function.comp_apply] at hξ
  rw [fourier_weylOperator_apply, hξ]

/-- The unitary Fourier transform exchanges translations and phase shifts in the Schrödinger
representation. -/
lemma intertwining_schrodingerRepresentation_fourier (n : ℕ) :
    (schrodingerRepresentation n).Intertwining (schrodingerRepresentation n)
      (fourierPhaseSpaceEquiv n) (Lp.fourierTransformₗᵢ (Space n) ℂ) := by
  intro x ψ
  have hd := (schrodingerRepresentation n).dense_smoothVectors (Space.symplecticForm_isAlt n)
    (schrodingerRepresentation_isRegular n)
  refine isClosed_eq (f := fun φ => Lp.fourierTransformₗᵢ (Space n) ℂ
    (schrodingerRepresentation n x φ)) (g := fun φ =>
      schrodingerRepresentation n (fourierPhaseSpaceEquiv n x)
        (Lp.fourierTransformₗᵢ (Space n) ℂ φ)) (by fun_prop) (by fun_prop) |>.closure_subset_iff.mpr
          (fun φ hφ => fourier_weylOperator_of_mem_smoothVectors x hφ) (hd ψ)

/-!

## C. Smooth vectors in frequency space

-/

/-- Fourier transformation preserves and reflects smoothness under Weyl displacements. -/
lemma fourier_mem_smoothVectors_schrodingerRepresentation_iff :
    𝓕 ψ ∈ (schrodingerRepresentation n).smoothVectors ↔
      ψ ∈ (schrodingerRepresentation n).smoothVectors :=
  (mem_smoothVectors_iff_of_intertwining (intertwining_schrodingerRepresentation_fourier n) ψ).symm

lemma fourierInv_mem_smoothVectors_schrodingerRepresentation_iff :
    𝓕⁻ ψ ∈ (schrodingerRepresentation n).smoothVectors ↔
      ψ ∈ (schrodingerRepresentation n).smoothVectors := by
  rw [← fourier_mem_smoothVectors_schrodingerRepresentation_iff (ψ := 𝓕⁻ ψ),
    fourier_fourierInv_eq]

/-- The frequency distribution of a smooth Schrödinger vector has finite radial moments
of every natural order. -/
lemma integrable_norm_pow_mul_norm_sq_fourier_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (k : ℕ) :
    Integrable (fun ξ : Space n => ‖ξ‖ ^ k * ‖𝓕 (⇑ψ) ξ‖ ^ 2) volume := by
  refine (integrable_norm_pow_mul_norm_sq_of_mem_smoothVectors_schrodingerRepresentation
    (fourier_mem_smoothVectors_schrodingerRepresentation_iff.mpr hψ) k).congr ?_
  filter_upwards [Lp.fourier_ae_eq
    (integrable_of_mem_smoothVectors_schrodingerRepresentation hψ)] with ξ hξ
  rw [hξ]

/-- A smooth Schrödinger vector has a smooth position wavefunction with uniformly bounded
derivatives of every order. -/
lemma exists_contDiff_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) :
    ∃ f : Space n → ℂ, ⇑ψ =ᵐ[volume] f ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ k : ℕ, ∃ C : ℝ, ∀ r, ‖iteratedFDeriv ℝ k f r‖ ≤ C := by
  have hi := fourierInv_mem_smoothVectors_schrodingerRepresentation_iff.mpr hψ
  have he := Lp.fourier_ae_eq (integrable_of_mem_smoothVectors_schrodingerRepresentation hi)
  rw [fourier_fourierInv_eq] at he
  exact ⟨_, he, contDiff_fourier_of_mem_smoothVectors_schrodingerRepresentation hi,
    exists_norm_iteratedFDeriv_fourier_le_of_mem_smoothVectors_schrodingerRepresentation hi⟩

/-- Every continuous wavefunction representing a smooth Schrödinger vector has uniformly
bounded derivatives after multiplication by any power of one plus squared radius. -/
lemma exists_norm_iteratedFDeriv_one_add_norm_sq_pow_mul_le_of_mem_smoothVectors
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) {f : Space n → ℂ}
    (hf : Continuous f) (he : ⇑ψ =ᵐ[volume] f) (m k : ℕ) :
    ∃ C : ℝ, ∀ r, ‖iteratedFDeriv ℝ k
      (fun x => ((1 + ‖x‖ ^ 2 : ℝ) ^ m : ℝ) * f x) r‖ ≤ C := by
  obtain ⟨χ, hχ, hw⟩ :=
    exists_one_add_norm_sq_pow_mul_of_mem_smoothVectors_schrodingerRepresentation hψ m
  obtain ⟨g, hg, hd, hb⟩ := exists_contDiff_of_mem_smoothVectors_schrodingerRepresentation hχ
  have heq : g = fun x => ((1 + ‖x‖ ^ 2 : ℝ) ^ m : ℝ) * f x := by
    refine Measure.eq_of_ae_eq (hg.symm.trans (hw.trans ?_)) hd.continuous (by fun_prop)
    filter_upwards [he] with x hx
    simp only [hx]
  rw [← heq]
  exact hb k

/-- A continuous wavefunction representing a smooth Schrödinger vector decays faster than
any inverse power of the radius. -/
lemma exists_norm_pow_mul_norm_le_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) {f : Space n → ℂ}
    (hf : Continuous f) (he : ⇑ψ =ᵐ[volume] f) (m : ℕ) :
    ∃ C : ℝ, ∀ r, ‖r‖ ^ m * ‖f r‖ ≤ C := by
  obtain ⟨C, hC⟩ := exists_norm_iteratedFDeriv_one_add_norm_sq_pow_mul_le_of_mem_smoothVectors
    hψ hf he m 0
  refine ⟨C, fun r => ?_⟩
  specialize hC r
  rw [norm_iteratedFDeriv_zero, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)] at hC
  exact le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg r)
    (by nlinarith [sq_nonneg (‖r‖ - 1)]) m) (norm_nonneg _)) hC

end QuantumMechanics.WeylSystem
