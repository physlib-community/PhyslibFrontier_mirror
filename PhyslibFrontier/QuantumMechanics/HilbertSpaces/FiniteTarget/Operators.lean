/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.FiniteTarget.Operators
/-!

# The action of matrices on the states of a finite system

## i. Overview

Physlib's `FiniteHilbertSpace.toOperator` turns a square matrix into an operator on the Hilbert
space `𝓗[d]` of a system with finitely many basis states. This file gives its action on a state.
The amplitudes of the state are multiplied by the matrix.

## ii. Key results

- `FiniteHilbertSpace.toOperator_apply_val_eq_mulVec` : the operator of a matrix multiplies the
  amplitudes of a state by the matrix.

## iii. Table of contents

- A. The action on amplitudes

## iv. References

* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, 10th anniversary
  ed., Chapter 2, Section 2.1.2 (linear operators and their matrix representations).
  <https://doi.org/10.1017/CBO9780511976667.006>. [ref: nielsen_chuang_qci]
* Wikipedia contributors, Matrix (mathematics), section Linear transformations (a matrix `A`
  acts on a vector `x` as the matrix product `A x`).
  <https://en.wikipedia.org/wiki/Matrix_(mathematics)#Linear_transformations>.
  [ref: wikipedia_matrix_mathematics]

-/

@[expose] public section

namespace QuantumMechanics

namespace FiniteHilbertSpace

open Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-!

## A. The action on amplitudes

-/

/-- The operator of a matrix multiplies the amplitudes of a state by the matrix. -/
lemma toOperator_apply_val_eq_mulVec (M : Matrix d d ℂ) (ψ : 𝓗[d]) :
    (toOperator M ψ).val.ofLp = M *ᵥ ψ.val.ofLp := by
  rw [toOperator, StarAlgEquiv.trans_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply]
  exact ofLp_toEuclideanCLM _ _

end FiniteHilbertSpace

end QuantumMechanics
