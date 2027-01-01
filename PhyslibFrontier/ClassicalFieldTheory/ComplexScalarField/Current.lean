/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.ComplexScalarField.EquationOfMotion
/-!

# The Noether current of a complex scalar field

## i. Overview

The global phase rotation `φ → e^{iα} φ` is a symmetry of the complex scalar field with Lagrangian
density `∂_μ φ* ∂^μ φ - V(|φ|²)`. By Noether's theorem it gives the current
`j^μ = i (φ ∂^μ φ* - φ* ∂^μ φ)`. It is the sum of the canonical momenta of `φ` and `φ*` times the
infinitesimal change `δφ = iφ` of the field and `δφ* = -iφ*` of its conjugate. The current is real.
Equivalently, it is the partial derivative of the Lagrangian density with respect to the derivatives
of the field, taken in the direction `δφ`.

For a field that satisfies the equation of motion, the current is conserved, `∂_μ j^μ = 0`. This is
the continuity equation. Equivalently, the time derivative of the charge density `j⁰` is minus the
divergence of the current `jⁱ` in space.

The metric is Physlib's mostly minus one. The derivative `∂_μ` is the derivative along the
coordinate `μ`, and `∂^μ` is `minkowskiMatrix μ μ` times `∂_μ`.

The conservation of the total charge `Q(t) = ∫ j⁰(t, x) dᵈx` is in
`PhyslibFrontier/ClassicalFieldTheory/ComplexScalarField/Charge.lean`.

## ii. Key results

- `ComplexScalarField.current` : the Noether current of the phase rotations.
- `ComplexScalarField.ofReal_current` : the current is `i (φ ∂^μ φ* - φ* ∂^μ φ)`.
- `ComplexScalarField.current_eq_two_re_canonicalMomentum_mul` : the current is the canonical
  momentum times the infinitesimal phase rotation, as in Noether's theorem.
- `ComplexScalarField.current_eq_fderiv_lagrangianDensityOfValues` : the current is the partial
  derivative of the Lagrangian density with respect to `∂_μ φ`, in the direction of the
  infinitesimal phase rotation `δφ = iφ`.
- `ComplexScalarField.sum_deriv_current_eq_zero` : the continuity equation `∂_μ j^μ = 0`.
- `ComplexScalarField.deriv_time_current_eq_neg_sum_deriv_space_current` : the time derivative of
  the charge density is minus the divergence of the current in space.
- `ComplexScalarField.current_chargeConjugate` : the charge conjugate field has the opposite
  current.

## iii. Table of contents

- A. The Noether current
- B. The continuity equation

## iv. References

* D. Tong, Quantum Field Theory lecture notes, sections 1.3.1 (Noether's Theorem) and 1.3.4
  (Internal Symmetries: the Noether current of the complex scalar field).
  <https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S1.html>. [ref: tong_qft]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, section 2.2
  (Noether's theorem for fields). [ref: peskin_schroeder_qft]

-/

@[expose] public section

open ComplexConjugate SpaceTime Topology
open scoped RealInnerProductSpace

namespace ComplexScalarField

variable {d : ℕ}

/-!

## A. The Noether current

-/

/-- The Noether current `j^μ = i (φ ∂^μ φ* - φ* ∂^μ φ)` of the global phase rotations of a complex
scalar field, for the component `μ`. It is real, and equals
`2 minkowskiMatrix μ μ Im (φ* ∂_μ φ)`. -/
noncomputable def current (φ : SpaceTime d → ℂ) (μ : Fin 1 ⊕ Fin d) : SpaceTime d → ℝ :=
  fun x => 2 * minkowskiMatrix μ μ * (conj (φ x) * ∂_ μ φ x).im

/-- The Noether current of a complex scalar field, as a complex number, is
`i (φ ∂^μ φ* - φ* ∂^μ φ)`. -/
lemma ofReal_current (φ : SpaceTime d → ℂ) (μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    (current φ μ x : ℂ) = Complex.I * (φ x * (minkowskiMatrix μ μ * conj (∂_ μ φ x)) -
      conj (φ x) * (minkowskiMatrix μ μ * ∂_ μ φ x)) := by
  have h : conj (φ x) * ∂_ μ φ x - φ x * conj (∂_ μ φ x) =
      2 * Complex.I * ((conj (φ x) * ∂_ μ φ x).im : ℝ) := by
    rw [show φ x * conj (∂_ μ φ x) = conj (conj (φ x) * ∂_ μ φ x) by simp [mul_comm],
      Complex.sub_conj]
    push_cast
    ring
  rw [current]
  push_cast
  linear_combination (Complex.I * (minkowskiMatrix μ μ : ℂ)) * h +
    (2 * (minkowskiMatrix μ μ : ℂ) * ((conj (φ x) * ∂_ μ φ x).im : ℝ)) * Complex.I_sq

/-- The Noether current of a complex scalar field is twice the real part of the canonical momentum
times the infinitesimal phase rotation `δφ = iφ`. -/
lemma current_eq_two_re_canonicalMomentum_mul (φ : SpaceTime d → ℂ) (μ : Fin 1 ⊕ Fin d)
    (x : SpaceTime d) :
    current φ μ x = 2 * (canonicalMomentum φ μ x * (Complex.I * φ x)).re := by
  simp only [current, canonicalMomentum]
  have : ((minkowskiMatrix μ μ : ℂ) * conj (∂_ μ φ x) * (Complex.I * φ x)).re =
      minkowskiMatrix μ μ * (conj (φ x) * ∂_ μ φ x).im := by
    simp [Complex.mul_re, Complex.mul_im]
    ring
  rw [this]
  ring

/-- The Noether current of the phase rotations of a complex scalar field is the partial derivative
of the Lagrangian density with respect to `∂_μ φ`, in the direction of the infinitesimal phase
rotation `δφ = iφ`. -/
lemma current_eq_fderiv_lagrangianDensityOfValues (S : ComplexScalarField) (φ : SpaceTime d → ℂ)
    (μ : Fin 1 ⊕ Fin d) (x : SpaceTime d) :
    current φ μ x = fderiv ℝ (lagrangianDensityOfValues S (φ x)) (fun ν => ∂_ ν φ x)
      (Pi.single μ (Complex.I * φ x)) := by
  have h : ⟪∂_ μ φ x, Complex.I * φ x⟫ = (starRingEnd ℂ (φ x) * ∂_ μ φ x).im := by
    simp [Complex.inner, Complex.mul_re, Complex.mul_im]
    ring
  rw [fderiv_lagrangianDensityOfValues_momentum, h, current]

/-- The Noether current of a complex scalar field is unchanged by a global phase rotation. -/
lemma current_phaseRotation (α : ℝ) {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ)
    (μ : Fin 1 ⊕ Fin d) : current (phaseRotation α φ) μ = current φ μ := by
  funext x
  simp only [current, deriv_phaseRotation α hφ, phaseRotation, map_mul]
  rw [show conj (Complex.exp (α * Complex.I)) * conj (φ x) *
      (Complex.exp (α * Complex.I) * ∂_ μ φ x) =
      (conj (Complex.exp (α * Complex.I)) * Complex.exp (α * Complex.I)) *
        (conj (φ x) * ∂_ μ φ x) by ring]
  simp [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
    Complex.norm_exp_ofReal_mul_I]

/-- The charge conjugate of a complex scalar field has the opposite Noether current. -/
lemma current_chargeConjugate {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ)
    (μ : Fin 1 ⊕ Fin d) : current (chargeConjugate φ) μ = -current φ μ := by
  funext x
  have h : (φ x * conj (∂_ μ φ x)).im = -(conj (φ x) * ∂_ μ φ x).im := by
    simp [Complex.mul_im]
    ring
  simp only [current, deriv_chargeConjugate hφ, chargeConjugate, Complex.conj_conj, Pi.neg_apply]
  rw [h]
  ring

lemma contDiff_current {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ) (μ : Fin 1 ⊕ Fin d) :
    ContDiff ℝ 1 (current φ μ) := by
  have hconj : ContDiff ℝ 1 fun y => conj (φ y) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp (hφ.of_le one_le_two)
  exact contDiff_const.mul (Complex.imCLM.contDiff.comp (hconj.mul (contDiff_deriv μ φ hφ)))

/-- The Noether current and its derivatives vanish at an event near which the complex scalar field
vanishes. -/
lemma current_and_deriv_eq_zero_of_eventuallyEq_zero {φ : SpaceTime d → ℂ} {x : SpaceTime d}
    (h : φ =ᶠ[𝓝 x] 0) (μ ν : Fin 1 ⊕ Fin d) :
    current φ μ x = 0 ∧ ∂_ ν (current φ μ) x = 0 := by
  have hzero : current φ μ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [h] with y hy
    simp [current, hy]
  refine ⟨hzero.eq_of_nhds, ?_⟩
  rw [SpaceTime.deriv_eq, hzero.fderiv_eq, fderiv_fun_const]
  rfl

lemma deriv_current {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ) (μ : Fin 1 ⊕ Fin d)
    (x : SpaceTime d) :
    ∂_ μ (current φ μ) x = 2 * minkowskiMatrix μ μ *
      (conj (∂_ μ φ x) * ∂_ μ φ x + conj (φ x) * ∂_ μ (∂_ μ φ) x).im := by
  have hφd : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hdφ : Differentiable ℝ (∂_ μ φ) := differentiable_deriv μ φ hφ
  have hconj : Differentiable ℝ (fun y => conj (φ y)) :=
    (Complex.conjCLE : ℂ →L[ℝ] ℂ).differentiable.comp hφd
  have hprod : Differentiable ℝ (fun y => conj (φ y) * ∂_ μ φ y) := hconj.mul hdφ
  have hcurrent : current φ μ =
      (2 * minkowskiMatrix μ μ) • (Complex.imCLM ∘ fun y => conj (φ y) * ∂_ μ φ y) := by
    funext y
    simp [current]
  have hmul : ∂_ μ (fun y => conj (φ y) * ∂_ μ φ y) = fun y =>
      conj (∂_ μ φ y) * ∂_ μ φ y + conj (φ y) * ∂_ μ (∂_ μ φ) y := by
    have := deriv_mul μ hconj hdφ
    rw [SpaceTime.deriv_conj hφd μ] at this
    exact this
  rw [hcurrent, deriv_const_smul μ _ (Complex.imCLM.differentiable.comp hprod),
    deriv_clm_comp μ Complex.imCLM hprod, hmul]
  rfl

/-!

## B. The continuity equation

-/

/-- The Noether current of a complex scalar field that satisfies the equation of motion is
conserved. -/
lemma sum_deriv_current_eq_zero {S : ComplexScalarField} {φ : SpaceTime d → ℂ}
    (hφ : ContDiff ℝ 2 φ) (h : S.EquationOfMotion φ) (x : SpaceTime d) :
    ∑ μ, ∂_ μ (current φ μ) x = 0 := by
  have hA (μ : Fin 1 ⊕ Fin d) : (conj (∂_ μ φ x) * ∂_ μ φ x).im = 0 := by
    simp [Complex.mul_im]
    ring
  have hterm (μ : Fin 1 ⊕ Fin d) : ∂_ μ (current φ μ) x =
      2 * minkowskiMatrix μ μ * (conj (φ x) * ∂_ μ (∂_ μ φ) x).im := by
    rw [deriv_current hφ, Complex.add_im, hA, zero_add]
  have hsum : ∑ μ, 2 * minkowskiMatrix μ μ * (conj (φ x) * ∂_ μ (∂_ μ φ) x).im =
      2 * (conj (φ x) * dAlembertian φ x).im := by
    rw [dAlembertian_apply, Finset.mul_sum, Complex.im_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    simp only [Complex.real_smul, mul_left_comm (conj (φ x)), Complex.im_ofReal_mul]
    ring
  have hB : (conj (φ x) * dAlembertian φ x).im = 0 := by
    have hc : conj (φ x) * φ x = ((‖φ x‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.conj_mul']
      push_cast
      rfl
    have hreal : conj (φ x) * dAlembertian φ x =
        ((-(_root_.deriv S.potential (‖φ x‖ ^ 2) * ‖φ x‖ ^ 2) : ℝ) : ℂ) := by
      rw [eq_neg_of_add_eq_zero_left (h x), Complex.real_smul]
      push_cast at hc ⊢
      linear_combination (-((_root_.deriv S.potential (‖φ x‖ ^ 2) : ℝ) : ℂ)) * hc
    rw [hreal, Complex.ofReal_im]
  rw [Finset.sum_congr rfl fun μ _ => hterm μ, hsum, hB, mul_zero]

/-- The time derivative of the charge density of the Noether current of the phase rotations of a
complex scalar field that satisfies the equation of motion is minus the spatial divergence of that
current. -/
lemma deriv_time_current_eq_neg_sum_deriv_space_current {S : ComplexScalarField}
    {φ : SpaceTime d → ℂ} (hφ : ContDiff ℝ 2 φ) (h : S.EquationOfMotion φ) (x : SpaceTime d) :
    ∂_ (Sum.inl 0) (current φ (Sum.inl 0)) x =
      -∑ i : Fin d, ∂_ (Sum.inr i) (current φ (Sum.inr i)) x := by
  have := sum_deriv_current_eq_zero hφ h x
  rw [Fintype.sum_sum_type, Fin.sum_univ_one] at this
  linarith

end ComplexScalarField
