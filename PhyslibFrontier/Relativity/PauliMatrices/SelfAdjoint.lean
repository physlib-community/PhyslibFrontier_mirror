/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.PauliMatrices.SelfAdjoint
/-!

# The covariant Pauli matrices of the spatial axes

## i. Overview

Physlib's `PauliMatrix.pauliSelfAdjoint'` gives the Pauli matrices with a lower spacetime index.
It is the basis used to write a four-vector as a self-adjoint matrix. Lowering the index with the
mostly minus metric flips the sign of the spatial matrices. In this module we record that the
spatial ones are the negatives of the Pauli matrices `σ (Sum.inr i)`. This lets results about the
action of `SL(2, ℂ)` on four-vectors be stated with the familiar Pauli matrices.

## ii. Key results

- `PauliMatrix.pauliSelfAdjoint'_inr_val` : the covariant Pauli matrix of a spatial axis is minus
  the Pauli matrix of that axis.

## iii. Table of contents

- A. The spatial matrices

## iv. References

* None.

-/

@[expose] public section

namespace PauliMatrix

/-!

## A. The spatial matrices

-/

/-- The covariant Pauli matrix of a spatial axis is minus the Pauli matrix of that axis, because
lowering a spatial index with the mostly minus metric flips its sign. -/
lemma pauliSelfAdjoint'_inr_val (i : Fin 3) :
    (pauliSelfAdjoint' (Sum.inr i)).1 = -σ (Sum.inr i) := by
  fin_cases i <;> rfl

end PauliMatrix
