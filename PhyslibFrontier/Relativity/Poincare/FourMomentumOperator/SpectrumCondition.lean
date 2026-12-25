/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.Basic
/-!

# The spectrum condition for the four-momentum operator

## i. Overview

A physical particle has nonnegative energy. In quantum field theory this is the spectrum
condition. The four-momenta of the states lie in the causal future of the origin, the forward
light cone and its interior. Here we show its expectation-value form on the one-particle Hilbert
space of a momentum orbit. Expectation values of the four-momentum along four-vectors in the
causal future of the origin are nonnegative.

Take the orbit of a reference momentum `q` in the causal future of the origin. Every four-momentum
`k` of the orbit is then in the causal future of the origin too, with `⟪k, k⟫ₘ = ⟪q, q⟫ₘ`. Take a
four-vector `a` in the causal future of the origin. By the reverse Cauchy–Schwarz inequality,
`⟪k, a⟫ₘ` is at least `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. The four-momentum operator along `a` multiplies the
wave function at `k` by `⟪k, a⟫ₘ`. So its expectation value in a state `f` is at least
`√⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖f‖ ^ 2`. In particular it is nonnegative.

Along the time basis vector the four-momentum operator measures the energy divided by the speed of
light. Its expectation value is then at least `√⟪q, q⟫ₘ` times the squared norm of the state. On a
massive orbit, `√⟪q, q⟫ₘ` is the product of the mass and the speed of light. So the energy of a
massive particle is at least its rest energy.

## ii. Key results

- `Lorentz.ISL2C.sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator` : the lower bound on
  the expectation value of the four-momentum operator along a causal future four-vector.
- `Lorentz.ISL2C.re_inner_fourMomentumOperator_nonneg` : this expectation value is nonnegative.
- `Lorentz.ISL2C.sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator_basis_inl` : the energy is at
  least the rest energy.

## iii. Table of contents

- A. The lower bound on the four-momentum
- B. The energy

## iv. References

* Wikipedia, Wightman axioms, section W0 (assumptions of relativistic quantum mechanics), the
  spectrum of the energy-momentum operator lies in the forward cone.
  <https://en.wikipedia.org/wiki/Wightman_axioms#W0_(assumptions_of_relativistic_quantum_mechanics)>
  [ref: wikipedia_wightman_axioms]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, orthochronous Lorentz transformations keep the sign of the time
  component of vectors that are not spacelike, so they keep each orbit of a given energy sign.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open LorentzGroup MeasureTheory Filter
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (μ : Measure (MulAction.orbit (restricted 3) q))

/-!

## A. The lower bound on the four-momentum

-/

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
The expectation value of the four-momentum operator along `a`, in a state `f` of its domain, is
at least `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ` times the squared norm of `f`. -/
lemma sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator
    (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3} (ha : Vector.causallyFollows 0 a)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    √⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2 ≤
      RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ a f)) := by
  have hpt : (fun k => RCLike.re (inner ℂ ((f : Lp E 2 μ) k) (fourMomentumOperator μ a f k)))
      =ᵐ[μ] fun k : MulAction.orbit (restricted 3) q =>
        ⟪(k : Vector 3), a⟫ₘ * ‖(f : Lp E 2 μ) k‖ ^ 2 := by
    filter_upwards [coeFn_fourMomentumOperator μ a f] with k hk
    rw [hk, inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      ← Complex.ofReal_pow, ← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
  have hf2 := (Lp.memLp (f : Lp E 2 μ)).integrable_norm_pow two_ne_zero
  rw [L2.norm_sq_eq_integral_norm_sq, ← integral_const_mul, L2.inner_def,
    ← integral_re (L2.integrable_inner _ _), integral_congr_ae hpt]
  refine integral_mono_ae (hf2.const_mul _) ((L2.integrable_inner _ _).re.congr hpt)
    (ae_of_all _ fun k => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  have hk := Vector.sqrt_mul_sqrt_le_minkowskiProduct_of_causallyFollows
    (Vector.causallyFollows_zero_of_mem_orbit hq k.2) ha
  rwa [Vector.minkowskiProduct_self_eq_of_mem_orbit k.2] at hk

/-- Take a reference momentum `q` and a four-vector `a`, both in the causal future of the origin.
The expectation value of the four-momentum operator along `a`, in a state `f` of its domain, is
nonnegative. -/
lemma re_inner_fourMomentumOperator_nonneg (hq : Vector.causallyFollows 0 q) {a : SpaceTime 3}
    (ha : Vector.causallyFollows 0 a) (f : (fourMomentumOperator (E := E) μ a).domain) :
    0 ≤ RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ a f)) :=
  (by positivity : (0 : ℝ) ≤ √⟪q, q⟫ₘ * √⟪a, a⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2).trans
    (sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator μ hq ha f)

/-!

## B. The energy

-/

/-- Take a reference momentum `q` in the causal future of the origin. The four-momentum operator
along the time basis vector measures the energy divided by the speed of light. Its expectation
value in a state `f` of its domain is at least `√⟪q, q⟫ₘ` times the squared norm of `f`. On a
massive orbit, `√⟪q, q⟫ₘ` is the product of the mass and the speed of light. -/
lemma sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator_basis_inl
    (hq : Vector.causallyFollows 0 q)
    (f : (fourMomentumOperator (E := E) μ (Vector.basis (Sum.inl 0))).domain) :
    √⟪q, q⟫ₘ * ‖(f : Lp E 2 μ)‖ ^ 2 ≤
      RCLike.re (inner ℂ (f : Lp E 2 μ) (fourMomentumOperator μ (Vector.basis (Sum.inl 0)) f)) := by
  have h1 : ⟪(Vector.basis (Sum.inl 0) : Vector 3), Vector.basis (Sum.inl 0)⟫ₘ = (1 : ℝ) := by
    rw [Vector.minkowskiProduct_basis_inl_left, Vector.timeComponent_basis_sum_inl]
  have ht : Vector.causallyFollows 0 (Vector.basis (Sum.inl 0) : Vector 3) := by
    rw [Vector.causallyFollows_zero_iff, h1, Vector.timeComponent_basis_sum_inl]
    exact ⟨zero_le_one, zero_le_one⟩
  have h := sqrt_mul_sqrt_mul_norm_sq_le_re_inner_fourMomentumOperator μ hq ht f
  rwa [h1, Real.sqrt_one, mul_one] at h

end Lorentz.ISL2C
