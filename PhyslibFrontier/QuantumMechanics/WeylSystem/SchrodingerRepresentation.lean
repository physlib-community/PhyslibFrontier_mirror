/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsRegular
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

This Weyl system is regular: `W_S(t x) ψ` depends continuously on `t`, so field operators
exist as generators of the groups `t ↦ W_S(t x)`. That it is irreducible, and that
`W_S(t x) = e^{it A̅_S(x)}` with `A_S(q, p) = q·Q + p·P`, is not proved here.

## ii. Key results

- `WeylSystem.schrodingerRepresentation` : the Weyl system `x ↦ W_S(x)` on `L²(ℝⁿ)`.
- `WeylSystem.schrodingerRepresentation_isRegular` : the Schrödinger representation is regular.

## iii. Table of contents

- A. The Schrödinger representation
- B. Regularity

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

/-!

## B. Regularity

-/

open Complex in
/-- The Schrödinger representation is regular: `W_S(t x) ψ` depends continuously on `t` for every
phase-space vector `x = (q, p)` and every state `ψ`. By the Weyl relations
`W_S(t x) = e^{iΠ((0, t p), (t q, 0))/2} W_S(0, t p) W_S(t q, 0)`, a continuous phase times a
shift by `t p` after a plane wave `e^{itq·r}`. The plane wave has continuous matrix elements, so it
is strongly continuous because it is unitary, and shifts are continuous in `L²(ℝⁿ)`. -/
lemma schrodingerRepresentation_isRegular (n : ℕ) : (schrodingerRepresentation n).IsRegular := by
  intro x ψ
  have hwave : Continuous fun t : ℝ => weylOperator (t • x.1, (0 : Space n)) ψ := by
    simpa using (schrodingerRepresentation n).continuous_apply_smul_apply_of_continuous_inner
      (Space.symplecticForm_isAlt n) (x.1, 0) ψ
      (fun φ => by simpa using continuous_inner_weylOperator_smul_zero x.1 φ ψ)
  refine ((Continuous.cexp (by simp only [Space.symplecticForm_apply]; fun_prop :
    Continuous fun t : ℝ =>
      I * Space.symplecticForm n ((0 : Space n), t • x.2) (t • x.1, 0) / 2)).smul
    (continuous_weylOperator_zero_smul_apply x.2 hwave)).congr fun t => ?_
  rw [Pi.smul_apply', ← mul_apply_eq_comp, weylOperator_mul_weylOperator, _root_.smul_apply,
    smul_smul, ← exp_add, neg_div, add_neg_cancel, exp_zero, one_smul, Prod.mk_add_mk, zero_add,
    add_zero]
  rfl

end WeylSystem

end QuantumMechanics
