/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Derivatives
/-!

# Derivatives of fields on spacetime

## i. Overview

The derivative `∂_ μ` of a finite superposition of differentiable fields, such as plane waves, is
the sum of their derivatives. Physlib's `SpaceTime.iteratedDeriv_sum` needs smooth terms.

A plane wave times a constant spinor is a complex scalar field times a constant vector. Its
derivative is the derivative of the scalar field times the vector.

A field composed with a Lorentz transformation has derivatives given by the chain rule. Applied
twice, it gives the second derivatives, as needed for the d'Alembertian and the Klein–Gordon
equation.

A field with several components, such as the chiral components of a Dirac spinor field, is
differentiated component by component.

Reflecting a field through the origin of spacetime, as time reversal combined with parity does,
reverses the sign of each of its derivatives.

## ii. Key results

- `SpaceTime.deriv_finset_sum` : the derivative of a finite sum of fields is the sum of their
  derivatives.
- `SpaceTime.deriv_sum_const_mul` : the derivative of a finite sum of real scalar fields with
  constant coefficients, such as a contraction with the Minkowski metric.
- `SpaceTime.deriv_smul_const` : the derivative of a scalar field times a constant vector.
- `SpaceTime.deriv_deriv_comp_lorentz_action` : the second derivative of a field composed with a
  Lorentz transformation.
- `SpaceTime.deriv_pi` : the derivative of a field with several components is taken component by
  component.
- `SpaceTime.deriv_inl_comp_space` and `SpaceTime.deriv_inr_comp_space` : the derivatives of a
  static field.
- `SpaceTime.deriv_conj` : the derivative of the complex conjugate of a complex field is the
  conjugate of its derivative.
- `SpaceTime.hasDerivAt_comp_toTimeAndSpace_symm` : the derivative in time, at a fixed position, of
  a field on spacetime.
- `SpaceTime.deriv_comp_neg` : reflecting a field through the origin reverses the sign of its
  derivatives.

## iii. Table of contents

- A. Derivatives of constant multiples and finite sums
- B. Derivatives of a scalar field times a constant
- C. Second derivatives of a field composed with a Lorentz transformation
- D. Derivatives of fields with several components
- E. Derivatives of static fields
- F. Derivatives of the complex conjugate
- G. Derivatives in time at a fixed position
- H. Derivatives of a field reflected through the origin

## iv. References

* Wikipedia, Dirac equation, section Plane wave solutions, for the plane waves times constant
  spinors, and their superpositions, whose derivatives these lemmas compute.
  <https://en.wikipedia.org/wiki/Dirac_equation#Plane_wave_solutions>.
  [ref: wikipedia_dirac_equation]
* Wikipedia, D'Alembert operator, introduction, the Lorentz invariance of the d'Alembertian,
  which these second derivatives are used to prove.
  <https://en.wikipedia.org/wiki/D%27Alembert_operator>. [ref: wikipedia_dalembert_operator]

-/

@[expose] public section

namespace SpaceTime

/-!

## A. Derivatives of constant multiples and finite sums

-/

/-- The derivative along the coordinate `μ` of a finite sum of differentiable fields is the sum of
their derivatives. -/
lemma deriv_finset_sum {d : ℕ} {ι M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) (s : Finset ι) {f : ι → SpaceTime d → M}
    (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    ∂_ μ (∑ i ∈ s, f i) = ∑ i ∈ s, ∂_ μ (f i) := by
  funext x
  rw [deriv_eq, fderiv_sum fun i hi => hf i hi x, Finset.sum_apply]
  simp only [sum_apply, deriv_eq]

/-- A constant factor passes through a spacetime coordinate derivative. -/
lemma deriv_const_mul {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) {f : SpaceTime d → ℝ}
    (hf : Differentiable ℝ f) : ∂_ μ (fun x => c * f x) = fun x => c * ∂_ μ f x := by
  funext x
  rw [deriv_eq, fderiv_const_mul (hf x), smul_apply, smul_eq_mul, deriv_eq]

/-- The derivative along the coordinate `μ` of a finite sum of differentiable real scalar fields
with constant coefficients `c i` is the sum of their derivatives with the same coefficients. -/
lemma deriv_sum_const_mul {d : ℕ} {ι : Type} (μ : Fin 1 ⊕ Fin d) (s : Finset ι) (c : ι → ℝ)
    {f : ι → SpaceTime d → ℝ} (hf : ∀ i ∈ s, Differentiable ℝ (f i)) :
    ∂_ μ (fun x => ∑ i ∈ s, c i * f i x) = fun x => ∑ i ∈ s, c i * ∂_ μ (f i) x := by
  funext x
  rw [deriv_eq, fderiv_fun_sum fun i hi => (hf i hi x).const_mul (c i), sum_apply]
  refine Finset.sum_congr rfl fun i hi => ?_
  exact congrFun (deriv_const_mul μ (c i) (hf i hi)) x

/-- For scalar fields `f` and `g` and a constant `c`, the coordinate derivative of
`fun x => f x - c * g x` is the derivative of `f` minus `c` times that of `g` along that axis. -/
lemma deriv_sub_const_mul {d : ℕ} (μ : Fin 1 ⊕ Fin d) (c : ℝ) {f g : SpaceTime d → ℝ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    ∂_ μ (fun x => f x - c * g x) = fun x => ∂_ μ f x - c * ∂_ μ g x := by
  funext x
  rw [deriv_eq, fderiv_fun_sub (hf x) ((hg x).const_mul c), sub_apply,
    ← deriv_eq, ← deriv_eq, deriv_const_mul μ c hg]

/-!

## B. Derivatives of a scalar field times a constant

-/

/-- The derivative along the coordinate `μ` of a differentiable complex scalar field times a
constant vector `v` is the derivative of the scalar field times `v`. A plane wave times a constant
spinor is a field of this form. -/
lemma deriv_smul_const {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℂ M]
    (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → ℂ} (hf : Differentiable ℝ f) (v : M) :
    ∂_ μ (fun x => f x • v) = fun x => ∂_ μ f x • v := by
  funext x
  rw [deriv_eq, fderiv_smul_const (hf x), ContinuousLinearMap.smulRight_apply, deriv_eq]

/-!

## C. Second derivatives of a field composed with a Lorentz transformation

-/

/-- The second derivative along the coordinate `μ` of a twice continuously differentiable field
`f` composed with a Lorentz transformation `Λ`. By the chain rule, applied twice, its value at an
event `x` is the sum over `ν` and `ρ` of the entries `Λ.1 ν μ` and `Λ.1 ρ μ` times the second
derivative `∂_ ρ (∂_ ν f)` at the transformed event `Λ • x`. This is the second-order form of
Physlib's `SpaceTime.deriv_comp_lorentz_action`. -/
lemma deriv_deriv_comp_lorentz_action {d : ℕ} {M : Type} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → M} (hf : ContDiff ℝ 2 f)
    (Λ : LorentzGroup d) (x : SpaceTime d) :
    ∂_ μ (∂_ μ (fun y => f (Λ • y))) x =
      ∑ ν, ∑ ρ, (Λ.1 ν μ * Λ.1 ρ μ) • ∂_ ρ (∂_ ν f) (Λ • x) := by
  have hd (ν : Fin 1 ⊕ Fin d) : Differentiable ℝ (fun y => ∂_ ν f (Λ • y)) :=
    (differentiable_deriv ν f hf).comp (Lorentz.Vector.actionCLM Λ).differentiable
  have h1 : ∂_ μ (fun y => f (Λ • y)) = ∑ ν, Λ.1 ν μ • (fun y => ∂_ ν f (Λ • y)) := by
    funext y
    rw [deriv_comp_lorentz_action μ f (hf.differentiable (by norm_num)) Λ y]
    simp only [Finset.sum_apply, Pi.smul_apply]
  rw [h1, deriv_finset_sum μ (f := fun ν => Λ.1 ν μ • (fun y => ∂_ ν f (Λ • y))) _
    fun ν _ => (hd ν).const_smul _]
  simp only [Finset.sum_apply]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [deriv_const_smul μ _ (hd ν), Pi.smul_apply,
    deriv_comp_lorentz_action μ _ (differentiable_deriv ν f hf), Finset.smul_sum]
  simp only [smul_smul]

/-!

## D. Derivatives of fields with several components

-/

/-- The derivative along the coordinate `μ` of a field with components `f i`, each differentiable,
is taken component by component. The chiral components of a Dirac spinor field
are an example. -/
lemma deriv_pi {d : ℕ} {ι M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) {f : ι → SpaceTime d → M} (hf : ∀ i, Differentiable ℝ (f i)) :
    ∂_ μ (fun x i => f i x) = fun x i => ∂_ μ (f i) x := by
  funext x
  rw [deriv_eq, fderiv_pi fun i => hf i x]
  rfl

/-- The derivative of the zero field vanishes. -/
@[simp]
lemma deriv_const_zero {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) : ∂_ μ (0 : SpaceTime d → M) = 0 :=
  deriv_const μ (0 : M)

/-!

## E. Derivatives of static fields

A static field depends only on the position in space, in a chosen inertial frame.

-/

/-- A static field does not change in time. -/
lemma deriv_inl_comp_space {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : Space d → M} (hf : Differentiable ℝ f) :
    ∂_ (Sum.inl 0) (fun x : SpaceTime d => f x.space) = 0 := by
  funext x
  rw [deriv_sum_inl 1 (fun x => f x.space) (hf.fun_comp space.differentiable)]
  simp

/-- The derivative of a static field along a spatial coordinate of spacetime is its spatial
derivative. -/
lemma deriv_inr_comp_space {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    {f : Space d → M} (hf : Differentiable ℝ f) (i : Fin d) :
    ∂_ (Sum.inr i) (fun x : SpaceTime d => f x.space) = fun x => Space.deriv i f x.space := by
  funext x
  rw [deriv_sum_inr 1 (fun x => f x.space) (hf.fun_comp space.differentiable)]
  simp only [space_toTimeAndSpace_symm]
  rfl

/-!

## F. Derivatives of the complex conjugate

-/

/-- The derivative of the complex conjugate of a differentiable complex field is the complex
conjugate of its derivative. -/
lemma deriv_conj {d : ℕ} {φ : SpaceTime d → ℂ} (hφ : Differentiable ℝ φ) (μ : Fin 1 ⊕ Fin d) :
    ∂_ μ (fun x => starRingEnd ℂ (φ x)) = fun x => starRingEnd ℂ (∂_ μ φ x) :=
  deriv_clm_comp μ (Complex.conjCLE : ℂ →L[ℝ] ℂ) hφ

/-!

## G. Derivatives in time at a fixed position

-/

/-- At a fixed position, the rate of change in time of a field on spacetime is the speed of light
times its derivative along the time coordinate of spacetime. -/
lemma hasDerivAt_comp_toTimeAndSpace_symm {d : ℕ} {M : Type} [NormedAddCommGroup M]
    [NormedSpace ℝ M] (c : SpeedOfLight) {f : SpaceTime d → M} (hf : Differentiable ℝ f)
    (x : Space d) (r : ℝ) :
    HasDerivAt (fun r : ℝ => f ((toTimeAndSpace c).symm (Time.toRealCLE.symm r, x)))
      ((c : ℝ) • ∂_ (Sum.inl 0) f ((toTimeAndSpace c).symm (Time.toRealCLE.symm r, x))) r := by
  have h := Time.hasDerivAt_comp_toRealCLE_symm (fun t => f ((toTimeAndSpace c).symm (t, x))) r
    (by fun_prop)
  rw [deriv_sum_inl c f hf, ContinuousLinearEquiv.apply_symm_apply, smul_smul,
    mul_one_div_cancel c.val_ne_zero, one_smul]
  exact h

/-!

## H. Derivatives of a field reflected through the origin

-/

/-- Reflecting a differentiable field through the origin of spacetime reverses the sign of each of
its derivatives. -/
lemma deriv_comp_neg {d : ℕ} {M : Type} [NormedAddCommGroup M] [NormedSpace ℝ M]
    (μ : Fin 1 ⊕ Fin d) {f : SpaceTime d → M} (hf : Differentiable ℝ f) :
    ∂_ μ (fun x => f (-x)) = fun x => -∂_ μ f (-x) := by
  funext x
  rw [deriv_eq, deriv_eq, fderiv_fun_comp _ (hf (-x)) (by fun_prop), fderiv_fun_neg]
  simp

end SpaceTime
