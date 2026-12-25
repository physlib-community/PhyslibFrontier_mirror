/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Fourier.Inversion
public import PhyslibFrontier.QuantumMechanics.Operators.WeylOperator.Basic
/-!

# Matrix elements of the Weyl operators

## i. Overview

The matrix element `⟨φ, W_S(q, p) ψ⟩` is the overlap of the state `φ` with the state `ψ` after `ψ`
has been shifted by `p` and multiplied by a plane wave of wavevector `q`. As a function on phase
space it is known as the Fourier–Wigner transform of the two states. For each shift `p` it is a
Fourier transform in `q`. Explicitly,
`⟨φ, W_S(q, p) ψ⟩ = e^{iq·p/2} ∫ φ(r)* ψ(r + p) e^{iq·r} dr`.

The matrix elements at all `q` therefore determine the product `φ(r)* ψ(r + p)` of the two
wavefunctions. We use this to show that for any two nonzero states `φ` and `ψ` there is a
phase-space vector `(q, p)` with `⟨φ, W_S(q, p) ψ⟩ ≠ 0`. Physically, shifts in position and in
momentum together take any nonzero state out of every proper closed subspace. This is the main step
in the irreducibility of the Schrödinger representation,
`WeylSystem.schrodingerRepresentation_isIrreducible`.

## ii. Key results

- `inner_weylOperator` : the matrix element as an integral over positions.
- `inner_weylOperator_eq_fourier` : the matrix element as a Fourier transform.
- `conj_mul_ae_eq_zero_of_inner_weylOperator_eq_zero` : if the matrix elements vanish for one shift
  `p` and all wavevectors, then `φ(r)* ψ(r + p) = 0` for almost every `r`.
- `eq_zero_or_eq_zero_of_inner_weylOperator_eq_zero` : if all matrix elements vanish, one of the
  two states is zero.

## iii. Table of contents

- A. The matrix elements as integrals
- B. States with vanishing matrix elements

## iv. References

* G. B. Folland, Harmonic Analysis in Phase Space, Chapter 1 (the Fourier–Wigner transform of
  two states, built from the matrix elements of the Schrödinger representation, and its use to
  show that this representation is irreducible). Folland puts `2π` in the exponent of the plane
  waves. [ref: folland1989harmonic]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. Its Theorem 3.2 states that the Schrödinger
  representation is irreducible. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Theorem 14.8 (the Stone–von Neumann theorem
  for the Weyl relations). [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

open Complex MeasureTheory
open SpaceDHilbertSpace
open scoped InnerProductSpace FourierTransform

variable {n : ℕ}

/-!

## A. The matrix elements as integrals

-/

/-- The matrix element of the Weyl operator at the phase-space vector `x = (q, p)` between two
states, `⟨φ, W_S(q, p) ψ⟩ = ∫ e^{iq·(r + p/2)} φ(r)* ψ(r + p) dr`. -/
lemma inner_weylOperator (x : Space n × Space n) (φ ψ : SpaceDHilbertSpace n) :
    ⟪φ, weylOperator x ψ⟫_ℂ =
      ∫ r, cexp (⟪x.1, r + (1 / 2 : ℝ) • x.2⟫_ℝ * I) * (starRingEnd ℂ (φ r) * ψ (r + x.2)) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [weylOperator_apply_ae x ψ] with r hr
  rw [hr, RCLike.inner_apply]
  ring

/-- At the phase-space vector `x = (q, p)`, the matrix element `⟨φ, W_S(q, p) ψ⟩` is, up to the
phase `e^{iq·p/2}`, the Fourier transform of `r ↦ φ(r)* ψ(r + p)`. The Fourier transform `𝓕` has
the kernel `e^{-2πi k·r}`, so it is evaluated at `k = -q/(2π)`. -/
lemma inner_weylOperator_eq_fourier (x : Space n × Space n) (φ ψ : SpaceDHilbertSpace n) :
    ⟪φ, weylOperator x ψ⟫_ℂ = cexp (⟪x.1, x.2⟫_ℝ / 2 * I) *
      𝓕 (fun r => starRingEnd ℂ (φ r) * ψ (r + x.2)) (-(2 * Real.pi)⁻¹ • x.1) := by
  rw [inner_weylOperator, Real.fourier_eq', ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun r => ?_)
  simp only [smul_eq_mul]
  rw [← mul_assoc (cexp _) (cexp _), ← exp_add]
  congr 2
  simp only [inner_add_right, inner_smul_right, real_inner_comm r x.1]
  push_cast
  field_simp
  ring

/-!

## B. States with vanishing matrix elements

-/

/-- If for one shift `p` the matrix elements `⟨φ, W_S(q, p) ψ⟩` vanish for every wavevector `q`,
then `φ(r)* ψ(r + p) = 0` for almost every position `r`. Physically, there is almost no position
where both `φ` and the shifted `ψ` are nonzero. The product is integrable because both wavefunctions
are square-integrable, and an integrable function with zero Fourier transform is zero. -/
lemma conj_mul_ae_eq_zero_of_inner_weylOperator_eq_zero (p : Space n) {φ ψ : SpaceDHilbertSpace n}
    (h : ∀ q, ⟪φ, weylOperator (q, p) ψ⟫_ℂ = 0) :
    (fun r => starRingEnd ℂ (φ r) * ψ (r + p)) =ᵐ[volume] 0 := by
  have hint : Integrable fun r => starRingEnd ℂ (φ r) * ψ (r + p) :=
    (memHS_coe φ).star.integrable_mul
      ((memHS_coe ψ).comp_measurePreserving (measurePreserving_add_right volume p))
  refine hint.ae_eq_zero_of_fourier_eq_zero fun k => ?_
  have hk := h (-(2 * Real.pi) • k)
  have hscale : -(2 * Real.pi)⁻¹ * -(2 * Real.pi) = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ Real.two_pi_pos.ne']
  rw [inner_weylOperator_eq_fourier, smul_smul, hscale, one_smul] at hk
  exact (mul_eq_zero.1 hk).resolve_left (exp_ne_zero _)

/-- If the matrix elements `⟨φ, W_S(q, p) ψ⟩` vanish for all phase-space vectors `x = (q, p)`,
then one of the two states is zero. So for any two nonzero states there is an `x` at which the
matrix element is nonzero.

For the proof, `|φ(r)| |ψ(r + p)| = 0` for almost every `r`, for each shift `p`. Integrating over
`r` and `p` in either order gives `(∫ |φ(r)| dr) (∫ |ψ(r)| dr) = 0`. The integrals may be infinite,
but one of them must be zero. -/
lemma eq_zero_or_eq_zero_of_inner_weylOperator_eq_zero {φ ψ : SpaceDHilbertSpace n}
    (h : ∀ x, ⟪φ, weylOperator x ψ⟫_ℂ = 0) : φ = 0 ∨ ψ = 0 := by
  have hφ : Measurable fun r => ‖φ r‖ₑ := (Lp.stronglyMeasurable φ).eNorm
  have hψ : Measurable fun r => ‖ψ r‖ₑ := (Lp.stronglyMeasurable ψ).eNorm
  have hzero : (∫⁻ r, ‖φ r‖ₑ) * ∫⁻ r, ‖ψ r‖ₑ = 0 := calc
    _ = ∫⁻ r, ∫⁻ p, ‖φ r‖ₑ * ‖ψ (r + p)‖ₑ := by
      rw [← lintegral_mul_const _ hφ]
      refine lintegral_congr fun r => ?_
      have hshift : Measurable fun p => ‖ψ (r + p)‖ₑ := hψ.comp (measurable_const_add r)
      rw [lintegral_const_mul _ hshift, lintegral_add_left_eq_self (fun p => ‖ψ p‖ₑ)]
    _ = ∫⁻ p, ∫⁻ r, ‖φ r‖ₑ * ‖ψ (r + p)‖ₑ :=
      lintegral_lintegral_swap ((hφ.comp measurable_fst).mul
        (hψ.comp (measurable_fst.add measurable_snd))).aemeasurable
    _ = 0 := by
      refine (lintegral_congr fun p => ?_).trans lintegral_zero
      refine (lintegral_congr_ae ?_).trans lintegral_zero
      filter_upwards [conj_mul_ae_eq_zero_of_inner_weylOperator_eq_zero p fun q => h (q, p)]
        with r hr
      rw [Pi.zero_apply, mul_eq_zero, map_eq_zero] at hr
      rcases hr with hr | hr <;> simp [hr]
  refine (mul_eq_zero.1 hzero).imp (fun h0 => ?_) fun h0 => ?_
  · exact Lp.eq_zero_iff_ae_eq_zero.2 (((lintegral_eq_zero_iff hφ).1 h0).mono fun r hr => by
      simpa using hr)
  · exact Lp.eq_zero_iff_ae_eq_zero.2 (((lintegral_eq_zero_iff hψ).1 h0).mono fun r hr => by
      simpa using hr)

end QuantumMechanics
