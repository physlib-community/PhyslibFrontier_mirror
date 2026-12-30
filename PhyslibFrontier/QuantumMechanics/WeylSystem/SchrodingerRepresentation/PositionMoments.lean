/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.SmoothVectors
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!

# Position moments of smooth Schrödinger vectors

## i. Overview

A smooth vector is one whose Weyl translates depend smoothly on the phase-space displacement
in the Hilbert space norm. Smoothness of the wavefunction in position alone does not suffice.

In the Schrödinger representation the generator of a phase shift along one coordinate
is multiplication by that coordinate. On smooth vectors we can iterate these generators.
Consequently multiplication by any polynomial in position preserves smooth vectors.
In particular these wavefunctions have finite position moments of all orders.

## ii. Key results

- `WeylSystem.generator_schrodingerRepresentation_position` : identification on the full domain.
- `WeylSystem.integrable_of_mem_smoothVectors_schrodingerRepresentation` : absolute integrability.

## iii. Table of contents

- A. Position generators
- B. Polynomial weights
- C. Integrability
- D. Fourier regularity

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.WeylSystem

open MeasureTheory SpaceDHilbertSpace Space Complex

variable {n : ℕ} {ψ : SpaceDHilbertSpace n}

/-!

## A. Position generators

-/

/-- The generator of phase shifts along a coordinate axis is the self-adjoint position
operator along that axis. -/
lemma generator_schrodingerRepresentation_position (j : Fin n) :
    (schrodingerRepresentation n).generator (basis j, 0) = 𝓧 volume j := by
  have h := CCRRepresentation.polynomialOperator_schrodingerRepresentation_position_le j
  rw [CCRSystem.position_eq, CCRRepresentation.polynomialOperator_ccrSystem] at h
  rw [← CCRRepresentation.closure_fieldOperator_schrodingerRepresentation]
  exact ((CCRRepresentation.fieldOperator_schrodingerRepresentation_isEssentiallySelfAdjoint
    (basis j, 0)).unique_self_adjoint_extension h (positionOperator_isSelfAdjoint volume j)).symm

/-- Multiplying a smooth Schrödinger vector by a position coordinate gives a smooth vector. -/
lemma exists_coord_mul_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (j : Fin n) :
    ∃ χ ∈ (schrodingerRepresentation n).smoothVectors,
      ⇑χ =ᵐ[volume] fun r => (r j : ℂ) * ψ r := by
  have h := (schrodingerRepresentation n).mem_graph_generator_of_mem_smoothVectors (basis j, 0) hψ
  rw [generator_schrodingerRepresentation_position] at h
  refine ⟨_, (schrodingerRepresentation n).smoothVectors.smul_mem (-I)
    ((schrodingerRepresentation n).fderiv_apply_mem_smoothVectors (basis j, 0) hψ), ?_⟩
  obtain ⟨u, hu, hv⟩ := (LinearPMap.mem_graph_iff _).1 h
  dsimp only at hu hv
  rw [← hv, ← hu]
  filter_upwards [mulOperator_apply_ae u] with r hr
  exact hr.trans (by simp [Space.coordCLM_apply, Space.coord_apply])

/-!

## B. Polynomial weights

-/

open MvPolynomial

/-- Any polynomial in the position coordinates maps smooth Schrödinger vectors to smooth
vectors. -/
lemma exists_eval_mul_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (p : MvPolynomial (Fin n) ℂ) :
    ∃ χ ∈ (schrodingerRepresentation n).smoothVectors,
      ⇑χ =ᵐ[volume] fun r => eval (fun j => (r j : ℂ)) p * ψ r := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    refine ⟨_, (schrodingerRepresentation n).smoothVectors.smul_mem a hψ, ?_⟩
    filter_upwards [Lp.coeFn_smul a ψ] with r hr
    simp [hr]
  | add p q hp hq =>
    obtain ⟨u, hu, hu'⟩ := hp
    obtain ⟨v, hv, hv'⟩ := hq
    refine ⟨_, (schrodingerRepresentation n).smoothVectors.add_mem hu hv, ?_⟩
    filter_upwards [Lp.coeFn_add u v, hu', hv'] with r hr h₁ h₂
    exact hr.trans (by simp only [Pi.add_apply, h₁, h₂, map_add, add_mul])
  | mul_X p j hp =>
    obtain ⟨u, hu, hu'⟩ := hp
    obtain ⟨v, hv, hv'⟩ := exists_coord_mul_of_mem_smoothVectors_schrodingerRepresentation hu j
    refine ⟨v, hv, ?_⟩
    filter_upwards [hu', hv'] with r h₁ h₂
    simp only [h₂, h₁, map_mul, eval_X]
    ring

/-- Smooth Schrödinger vectors remain smooth after multiplication by any natural power
of one plus the squared distance from the origin. -/
lemma exists_one_add_norm_sq_pow_mul_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (k : ℕ) :
    ∃ χ ∈ (schrodingerRepresentation n).smoothVectors,
      ⇑χ =ᵐ[volume] fun r => ((1 + ‖r‖ ^ 2 : ℝ) ^ k : ℝ) * ψ r := by
  obtain ⟨χ, hχ, he⟩ := exists_eval_mul_of_mem_smoothVectors_schrodingerRepresentation hψ
    ((1 + ∑ j : Fin n, X j ^ 2) ^ k)
  refine ⟨χ, hχ, ?_⟩
  filter_upwards [he] with r hr
  simp [hr, Space.norm_sq_eq]

/-!

## C. Integrability

-/

/-- The squared amplitude of a smooth Schrödinger vector has finite radial
moments of every natural order. -/
lemma integrable_norm_pow_mul_norm_sq_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (k : ℕ) :
    Integrable (fun r : Space n => ‖r‖ ^ k * ‖ψ r‖ ^ 2) volume := by
  obtain ⟨χ, _, he⟩ :=
    exists_one_add_norm_sq_pow_mul_of_mem_smoothVectors_schrodingerRepresentation hψ k
  refine ((Lp.memLp χ).norm.integrable_mul (Lp.memLp ψ).norm).mono'
    ((by fun_prop : Continuous fun r : Space n => ‖r‖ ^ k).aestronglyMeasurable.mul
      (by
          simp only [sq]
          exact (Lp.aestronglyMeasurable ψ).norm.mul (Lp.aestronglyMeasurable ψ).norm)) ?_
  filter_upwards [he] with r hr
  rw [Real.norm_of_nonneg (by positivity), Pi.mul_apply, hr, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity), mul_assoc, ← sq]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg r)
    (by nlinarith [sq_nonneg (‖r‖ - 1)]) k) (sq_nonneg _)

/-- A smooth vector of the Schrödinger representation is absolutely integrable. -/
lemma integrable_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) : Integrable (⇑ψ) volume := by
  let k := Module.finrank ℝ (Space n) + 1
  obtain ⟨χ, _, he⟩ :=
    exists_one_add_norm_sq_pow_mul_of_mem_smoothVectors_schrodingerRepresentation hψ k
  have hk : (Module.finrank ℝ (Space n) : ℝ) < 4 * (k : ℝ) := by
    simp only [k, Nat.cast_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ (Space n))]
  have hw : MemLp (fun r : Space n => ((1 + ‖r‖ ^ 2) ^ k)⁻¹) 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm (by fun_prop)]
    refine (integrable_rpow_neg_one_add_norm_sq hk).congr ?_
    filter_upwards with r
    rw [Real.norm_of_nonneg (by positivity), show -(4 * (k : ℝ)) / 2 =
      -((k : ℝ) * 2) by ring, Real.rpow_neg (by positivity), inv_pow,
      Real.rpow_mul (by positivity), Real.rpow_natCast, Real.rpow_two]
  refine (hw.ofReal.integrable_mul (Lp.memLp χ)).congr ?_
  filter_upwards [he] with r hr
  have hn : (1 + ‖r‖ ^ 2) ^ k ≠ (0 : ℝ) := by positivity
  exact show Complex.ofReal (((1 + ‖r‖ ^ 2) ^ k)⁻¹) * χ r = ψ r by
    rw [hr, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hn, ofReal_one, one_mul]

/-- Every polynomial position weight gives an absolutely integrable wavefunction on smooth
Schrödinger vectors. -/
lemma integrable_eval_mul_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (p : MvPolynomial (Fin n) ℂ) :
    Integrable (fun r : Space n => eval (fun j => (r j : ℂ)) p * ψ r) volume := by
  obtain ⟨χ, hχ, he⟩ := exists_eval_mul_of_mem_smoothVectors_schrodingerRepresentation hψ p
  exact (integrable_of_mem_smoothVectors_schrodingerRepresentation hχ).congr he

/-- All absolute radial moments of a smooth vector of the Schrödinger representation
are finite. -/
lemma integrable_norm_pow_mul_norm_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (k : ℕ) :
    Integrable (fun r : Space n => ‖r‖ ^ k * ‖ψ r‖) volume := by
  obtain ⟨χ, hχ, he⟩ :=
    exists_one_add_norm_sq_pow_mul_of_mem_smoothVectors_schrodingerRepresentation hψ k
  refine (integrable_of_mem_smoothVectors_schrodingerRepresentation hχ).mono
    ((by fun_prop : Continuous fun r : Space n => ‖r‖ ^ k).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable ψ).norm) ?_
  filter_upwards [he] with r hr
  rw [hr, norm_mul, norm_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg r)
    (by nlinarith [sq_nonneg (‖r‖ - 1)]) k) (norm_nonneg _)

/-!

## D. Fourier regularity

-/

open FourierTransform

/-- The Fourier integral of a smooth Schrödinger vector is smooth in frequency. -/
lemma contDiff_fourier_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (𝓕 (⇑ψ)) :=
  Real.contDiff_fourier fun k _ =>
    integrable_norm_pow_mul_norm_of_mem_smoothVectors_schrodingerRepresentation hψ k

/-- Each derivative of the Fourier integral of a smooth Schrödinger vector is bounded
uniformly in frequency. -/
lemma exists_norm_iteratedFDeriv_fourier_le_of_mem_smoothVectors_schrodingerRepresentation
    (hψ : ψ ∈ (schrodingerRepresentation n).smoothVectors) (k : ℕ) :
    ∃ C : ℝ, ∀ ξ : Space n, ‖iteratedFDeriv ℝ k (𝓕 (⇑ψ)) ξ‖ ≤ C := by
  rw [Real.iteratedFDeriv_fourier (N := ⊤) (fun m _ =>
    integrable_norm_pow_mul_norm_of_mem_smoothVectors_schrodingerRepresentation hψ m)
    (Lp.aestronglyMeasurable ψ) le_top]
  exact ⟨_, Real.norm_fourier_le_integral_norm _⟩

end QuantumMechanics.WeylSystem
