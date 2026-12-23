/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Basic
/-!

# The Lorentz group preserves the Minkowski metric in components

## i. Overview

A Lorentz transformation preserves the Minkowski metric. Physlib states this as a matrix
identity, `LorentzGroup.mul_minkowskiMatrix_mul_transpose`. Since the Minkowski matrix is
diagonal, the identity has a short form in components: a sum over one index, with the diagonal
entry of the Minkowski matrix as the weight. This is the form that appears when the chain rule
is applied twice to a field composed with a Lorentz transformation, as for the d'Alembertian.

## ii. Key results

- `LorentzGroup.sum_minkowskiMatrix_mul_mul_eq` : the components of a Lorentz transformation,
  weighted by the diagonal of the Minkowski matrix, reproduce the Minkowski matrix.

## iii. Table of contents

- A. The Minkowski metric in components

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, the Lorentz group as the group preserving the Minkowski metric.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace LorentzGroup

variable {d : ℕ}

/-!

## A. The Minkowski metric in components

-/

/-- A Lorentz transformation `Λ` preserves the Minkowski metric, written in components. The sum
over `μ` of `minkowskiMatrix μ μ` times the entries `Λ.1 ν μ` and `Λ.1 ρ μ` is the entry
`minkowskiMatrix ν ρ`. -/
lemma sum_minkowskiMatrix_mul_mul_eq (Λ : LorentzGroup d) (ν ρ : Fin 1 ⊕ Fin d) :
    ∑ μ, minkowskiMatrix μ μ * (Λ.1 ν μ * Λ.1 ρ μ) = minkowskiMatrix ν ρ := by
  rw [← congrFun (congrFun (mul_minkowskiMatrix_mul_transpose (Λ := Λ)) ν) ρ, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [Matrix.mul_apply, Finset.sum_eq_single μ (fun κ _ h => by
    rw [minkowskiMatrix.off_diag_zero h, mul_zero]) (by simp), Matrix.transpose_apply]
  ring

end LorentzGroup
