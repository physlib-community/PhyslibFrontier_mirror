/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CARSystem.Basic
/-!

# Majorana two-point functions

## i. Overview

For any normalised vector the canonical anticommutation relations fix the symmetric
part of the two-point function. The imaginary part is antisymmetric and bounded by
the area of the parallelogram spanned by the labels. For a vacuum we can compute
contractions directly from scalar anticommutators with annihilation operators.

## ii. Key results

- `CARSystem.twoPointFunction_re` : the symmetric part is the CAR form.
- `CARSystem.twoPointFunction_im_sq_le` : the covariance bound.

## iii. Table of contents

- A. The two-point function
- B. Annihilation operators
- C. Complex labels

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 10.1, definition and Theorem 42,
  https://arxiv.org/pdf/math-ph/0511030#page=46. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics.CARSystem

open Complex
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {g : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {Ψ : H}

/-!

## A. The two-point function

-/

/-- The ordered two-point function of Majorana fields in the vector `Ψ`. -/
noncomputable def twoPointFunction (B : CARSystem g (H →L[ℂ] H)) (Ψ : H) (x y : V) : ℂ :=
  ⟪Ψ, B x (B y Ψ)⟫_ℂ

lemma twoPointFunction_eq_inner (B : CARSystem g (H →L[ℂ] H)) (Ψ : H) (x y : V) :
    B.twoPointFunction Ψ x y = ⟪Ψ, B x (B y Ψ)⟫_ℂ := rfl

/-- The real part of the Majorana two-point function is fixed by the CAR. -/
lemma twoPointFunction_re (B : CARSystem g (H →L[ℂ] H)) (h : ‖Ψ‖ = 1) (x y : V) :
    (B.twoPointFunction Ψ x y).re = g x y := by
  rw [twoPointFunction_eq_inner]
  have he := congrArg (fun T : H →L[ℂ] H => ⟪Ψ, T Ψ⟫_ℂ) (B.anticommutation_relation x y)
  simp [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h] at he
  have hs : ⟪Ψ, B y (B x Ψ)⟫_ℂ = starRingEnd ℂ ⟪Ψ, B x (B y Ψ)⟫_ℂ := by
    rw [← B.inner_apply_left y, ← B.inner_apply_left x, inner_conj_symm]
  rw [hs] at he
  have hr := congrArg Complex.re he
  simp only [Complex.add_re, Complex.conj_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, mul_zero, sub_zero] at hr
  linarith

/-- The imaginary part of the Majorana two-point function changes sign under exchange. -/
lemma twoPointFunction_im_swap (B : CARSystem g (H →L[ℂ] H)) (Ψ : H) (x y : V) :
    (B.twoPointFunction Ψ y x).im = -(B.twoPointFunction Ψ x y).im := by
  rw [twoPointFunction_eq_inner, twoPointFunction_eq_inner,
    ← B.inner_apply_left y, ← inner_conj_symm, B.inner_apply_left, Complex.conj_im]

/-- The squared norm of a Majorana excitation is the squared length of its label. -/
lemma norm_apply_sq_of_norm_eq_one (B : CARSystem g (H →L[ℂ] H)) (h : ‖Ψ‖ = 1) (x : V) :
    ‖B x Ψ‖ ^ 2 = g x x := by
  simpa [twoPointFunction_eq_inner, ← B.inner_apply_left, inner_self_eq_norm_sq_to_K,
    ← Complex.ofReal_pow] using
    B.twoPointFunction_re h x x

/-- The antisymmetric part of the Majorana correlation obeys a sharp covariance bound. -/
lemma twoPointFunction_im_sq_le (B : CARSystem g (H →L[ℂ] H)) (h : ‖Ψ‖ = 1) (x y : V) :
    (B.twoPointFunction Ψ x y).im ^ 2 ≤ g x x * g y y - g x y ^ 2 := by
  have he := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℂ) (B x Ψ) (B y Ψ)) 2
  rw [B.inner_apply_left, ← B.twoPointFunction_eq_inner,
    Complex.sq_norm, Complex.normSq_apply, B.twoPointFunction_re h,
    mul_pow, B.norm_apply_sq_of_norm_eq_one h, B.norm_apply_sq_of_norm_eq_one h] at he
  linarith

/-!

## B. Annihilation operators

-/

/-- The scalar anticommutator of the annihilation part of a field with a second field
is their vacuum two-point function. -/
lemma twoPointFunction_of_annihilation (B : CARSystem g (H →L[ℂ] H)) (h : ‖Ψ‖ = 1)
    (x y : V) (a : H →L[ℂ] H) (ha : a Ψ = 0) (had : star a Ψ = B x Ψ)
    (c : ℂ) (hc : a * B y + B y * a = c • 1) : B.twoPointFunction Ψ x y = c := by
  have he := congrArg (fun T : H →L[ℂ] H => T Ψ) hc
  simp [ha] at he
  rw [twoPointFunction_eq_inner, ← B.inner_apply_left, ← had,
    ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_left, he, inner_smul_right,
    inner_self_eq_one_of_norm_eq_one h, mul_one]

/-!

## C. Complex labels

-/

/-- If the two-point function of fields with complex labels is the one-particle inner product, as in
the vacuum, then multiplying the label by the imaginary unit `I` multiplies the vector the field
creates from the state by `I`. -/
lemma apply_I_smul_apply_of_twoPointFunction_eq_inner {ι : Type*} [Fintype ι]
    (D : CARSystem (innerₗ (EuclideanSpace ℂ ι)) (H →L[ℂ] H))
    (hv : ∀ x y, D.twoPointFunction Ψ x y = ⟪x, y⟫_ℂ) (x : EuclideanSpace ℂ ι) :
    D (I • x) Ψ = I • D x Ψ := by
  have h (y z : EuclideanSpace ℂ ι) : ⟪D y Ψ, D z Ψ⟫_ℂ = ⟪y, z⟫_ℂ := by
    rw [D.inner_apply_left, ← D.twoPointFunction_eq_inner, hv]
  rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℂ)]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, h, conj_I]
  ring

end QuantumMechanics.CARSystem
