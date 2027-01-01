/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.KinkFluctuation.KinkFactorizationOperator
/-!

# The adjoint factorization operator of the φ⁴ kink

## i. Overview

The linear stability of the static φ⁴ kink rests on its fluctuation operator being a product of two
first-order operators, `H = A† A`. The right factor is the factorization operator `A = d/dx + W`,
where `W` is the superpotential of the kink. The left factor `A† = -d/dx + W` is its formal adjoint.

The derivatives are Lean's `deriv`, which is zero where a function is not differentiable. So the
operator has this meaning for differentiable functions.

## ii. Key results

- `ScalarField.PhiFour.kinkFactorizationOperatorAdjoint` : the operator `A†`.
- `kinkFluctuationOperator_eq_kinkFactorizationOperatorAdjoint_kinkFactorizationOperator` :
  the factorization.

## iii. Table of contents

- A. The adjoint operator
- B. The factorization

## iv. References

* Wikipedia contributors, Supersymmetric quantum mechanics,
  [section "Example: the harmonic oscillator"](https://en.wikipedia.org/wiki/Supersymmetric_quantum_mechanics#Example:_the_harmonic_oscillator),
  for the factorization of a Hamiltonian with a superpotential.
  [ref: wikipedia_supersymmetric_quantum_mechanics]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

variable (P : PhiFour) (x₀ : ℝ)

/-!

## A. The adjoint operator

-/

/-- The operator `-d/dx + W`, the formal adjoint of `d/dx + W`, where `W` is the superpotential of
the φ⁴ kink centered at `x₀`. -/
def kinkFactorizationOperatorAdjoint (χ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -deriv χ x + P.kinkSuperpotential x₀ x * χ x

/-!

## B. The factorization

-/

/-- The fluctuation operator of the φ⁴ kink is the product of the first-order operators `-d/dx + W`
and `d/dx + W`, where `W` is the superpotential of the kink. -/
lemma kinkFluctuationOperator_eq_kinkFactorizationOperatorAdjoint_kinkFactorizationOperator
    {ψ : ℝ → ℝ} {x : ℝ} (h : DifferentiableAt ℝ ψ x) (h' : DifferentiableAt ℝ (deriv ψ) x) :
    P.kinkFluctuationOperator x₀ ψ x =
      P.kinkFactorizationOperatorAdjoint x₀ (P.kinkFactorizationOperator x₀ ψ) x := by
  rw [kinkFactorizationOperatorAdjoint, (P.hasDerivAt_kinkFactorizationOperator x₀ h h').deriv]
  ring

end ScalarField.PhiFour
