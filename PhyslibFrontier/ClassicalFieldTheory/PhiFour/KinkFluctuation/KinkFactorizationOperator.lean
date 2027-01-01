/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.KinkFluctuation.Basic
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.KinkSuperpotential
/-!

# The factorization operator of the φ⁴ kink

## i. Overview

Small perturbations of the static φ⁴ kink are governed by its fluctuation operator `H`. Writing
`H` as a product `A† A`, with `A` a first-order operator, is the key to the linear stability of the
kink. The perturbations that `A` sends to zero cost no energy to second order. For the kink they
are the multiples of its slope, which make up the translational mode.

Let `m` be the mass of small oscillations about a vacuum, `x₀` the center of the kink and
`y = m (x - x₀) / 2`. The superpotential of the kink is `W = m tanh y`. We call `A = d/dx + W` the
factorization operator of the kink.

The derivatives are Lean's `deriv`, which is zero where a function is not differentiable. So the
operator has this meaning for differentiable functions.

## ii. Key results

- `ScalarField.PhiFour.kinkFactorizationOperator` : the operator `A`.
- `ScalarField.PhiFour.kinkFactorizationOperator_eq_zero_iff` : the kernel of `A`.

## iii. Table of contents

- A. The factorization operator
- B. The kernel of the factorization operator

## iv. References

* Wikipedia contributors, Supersymmetric quantum mechanics,
  [section "Example: the harmonic oscillator"](https://en.wikipedia.org/wiki/Supersymmetric_quantum_mechanics#Example:_the_harmonic_oscillator),
  for the factorization of a Hamiltonian with a superpotential.
  [ref: wikipedia_supersymmetric_quantum_mechanics]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Real

variable (P : PhiFour) (x₀ : ℝ)

/-!

## A. The factorization operator

-/

/-- The operator `d/dx + W`, where `W` is the superpotential of the φ⁴ kink centered at `x₀`. -/
def kinkFactorizationOperator (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  deriv ψ x + P.kinkSuperpotential x₀ x * ψ x

lemma kinkFactorizationOperator_apply (ψ : ℝ → ℝ) (x : ℝ) :
    P.kinkFactorizationOperator x₀ ψ x = deriv ψ x + P.kinkSuperpotential x₀ x * ψ x := rfl

lemma hasDerivAt_kinkFactorizationOperator {ψ : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ ψ x)
    (h' : DifferentiableAt ℝ (deriv ψ) x) :
    HasDerivAt (P.kinkFactorizationOperator x₀ ψ)
      (P.kinkSuperpotential x₀ x * P.kinkFactorizationOperator x₀ ψ x -
        P.kinkFluctuationOperator x₀ ψ x) x := by
  convert h'.hasDerivAt.add ((P.hasDerivAt_kinkSuperpotential x₀ x).mul h.hasDerivAt) using 1
  · rfl
  rw [kinkFluctuationOperator_eq_tanh, kinkFactorizationOperator_apply,
    kinkSuperpotential_apply]
  ring

/-!

## B. The kernel of the factorization operator

-/

/-- The operator `d/dx + W`, with `W` the superpotential of the φ⁴ kink, sends a differentiable
function to zero exactly when the function is a multiple of the slope of the kink. -/
lemma kinkFactorizationOperator_eq_zero_iff {ψ : ℝ → ℝ} (hψ : Differentiable ℝ ψ) :
    (∀ x, P.kinkFactorizationOperator x₀ ψ x = 0) ↔
      ∃ c : ℝ, ψ = fun x => c * deriv (P.kink x₀) x := by
  have hK := P.mass_mul_vacuumAmplitude_div_two_pos.ne'
  have hc (x : ℝ) : cosh (P.mass / 2 * (x - x₀)) ^ 2 ≠ 0 := pow_ne_zero 2 (cosh_pos _).ne'
  have hf (x : ℝ) : HasDerivAt (fun z => ψ z * cosh (P.mass / 2 * (z - x₀)) ^ 2)
      (cosh (P.mass / 2 * (x - x₀)) ^ 2 * P.kinkFactorizationOperator x₀ ψ x) x := by
    have hy := ((hasDerivAt_id' x).sub_const x₀).const_mul (P.mass / 2)
    convert (hψ x).hasDerivAt.mul (((hasDerivAt_cosh _).comp x hy).pow 2) using 1
    · rfl
    simp only [kinkFactorizationOperator_apply, kinkSuperpotential_apply, Function.comp_apply,
      Pi.pow_apply, sinh_eq_tanh_mul_cosh, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
    ring
  constructor
  · intro h
    refine ⟨ψ x₀ / (P.mass * P.vacuumAmplitude / 2), funext fun x => ?_⟩
    have h1 := is_const_of_deriv_eq_zero (fun z => (hf z).differentiableAt)
      (fun z => by rw [(hf z).deriv, h z, mul_zero]) x x₀
    simp only [sub_self, mul_zero, cosh_zero, one_pow, mul_one] at h1
    rw [P.deriv_kink_eq_mul_one_div_cosh_sq, ← mul_assoc, div_mul_cancel₀ _ hK, ← h1,
      mul_one_div, mul_div_cancel_right₀ _ (hc x)]
  · rintro ⟨c, hψc⟩ x
    have h1 : (fun z => ψ z * cosh (P.mass / 2 * (z - x₀)) ^ 2) =
        fun _ => c * (P.mass * P.vacuumAmplitude / 2) := by
      funext z
      rw [congrFun hψc z, P.deriv_kink_eq_mul_one_div_cosh_sq, mul_assoc, mul_assoc,
        one_div_mul_cancel (hc z), mul_one]
    have h2 := hf x
    rw [h1] at h2
    exact (mul_eq_zero.mp (h2.unique (hasDerivAt_const x _))).resolve_left (hc x)

end ScalarField.PhiFour
