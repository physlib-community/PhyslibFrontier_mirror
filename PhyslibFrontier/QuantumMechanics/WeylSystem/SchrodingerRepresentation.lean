/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import PhyslibFrontier.QuantumMechanics.Operators.WeylOperator
/-!

# The Schrödinger representation of the Weyl relations

## i. Overview

For a particle in `n` dimensions the phase space is `ℝ²ⁿ = ℝⁿ × ℝⁿ`, with the symplectic form
`Π((q, p), (q', p')) = q·p' - p·q'` of `Space.symplecticForm`. The Schrödinger representation of
the Weyl relations assigns to each phase-space vector `(q, p)` the Weyl operator
`(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)` on `L²(ℝⁿ)`, the operator `weylOperator`. Here we
package these operators as a `WeylSystem`, using the Weyl relations proved for `weylOperator`.
This is the Hilbert space representation of the Weyl relations for a particle in `n` dimensions.

That this Weyl system is regular and irreducible, and that `W_S(t x) = e^{it A̅_S(x)}` with
`A_S(q, p) = q·Q + p·P`, is not proved here.

## ii. Key results

- `WeylSystem.schrodingerRepresentation` : the Weyl system `x ↦ W_S(x)` on `L²(ℝⁿ)`.

## iii. Table of contents

- A. The Schrödinger representation

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 14. [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

/-!

## A. The Schrödinger representation

-/

/-- The Schrödinger representation of the Weyl relations: the Weyl system on `L²(ℝⁿ)` for the
standard symplectic form, whose Weyl operator at the phase-space vector `(q, p)` is
`(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)`. -/
noncomputable def schrodingerRepresentation (n : ℕ) :
    WeylSystem (Space.symplecticForm n) (SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n) where
  toFun := weylOperator
  apply_zero' := weylOperator_zero
  star_apply' := star_weylOperator
  apply_mul_apply' := weylOperator_mul_weylOperator

@[simp]
lemma schrodingerRepresentation_apply {n : ℕ} (x : Space n × Space n) :
    schrodingerRepresentation n x = weylOperator x := rfl

end WeylSystem

end QuantumMechanics
