/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
/-!

# The Lorentz group in components

## i. Overview

A Lorentz transformation preserves the Minkowski metric. Physlib states this as a matrix
identity, `LorentzGroup.mul_minkowskiMatrix_mul_transpose`. Since the Minkowski matrix is
diagonal, the identity has a short form in components. It is a sum over one index, with the
diagonal entry of the Minkowski matrix as the weight. This is the form that appears when the chain
rule is applied twice to a field composed with a Lorentz transformation, as for the d'Alembertian.

The little group of a four-momentum along a basis vector consists of the Lorentz transformations
fixing that basis vector. A Lorentz transformation fixes a basis vector exactly when the
corresponding column of its matrix is that of the identity matrix. Its inverse then fixes the
basis vector too. Since the inverse matrix is the transpose up to the signs of the Minkowski
metric, the corresponding row of the matrix is also that of the identity matrix.

The columns of the matrix of a Lorentz transformation are the images of the basis vectors. So a
Lorentz transformation is determined by its action on Lorentz vectors, and the action is faithful.

## ii. Key results

- `LorentzGroup.sum_minkowskiMatrix_mul_mul_eq` : the components of a Lorentz transformation,
  weighted by the diagonal of the Minkowski matrix, reproduce the Minkowski matrix.
- `LorentzGroup.smul_basis_eq_basis_iff` : a Lorentz transformation fixes a basis vector exactly
  when the corresponding column of its matrix equals that of the identity matrix.
- `LorentzGroup.val_apply_eq_of_smul_basis_eq` : the corresponding row of its matrix then equals
  that of the identity matrix too.
- `LorentzGroup.instFaithfulSMulVector` : a Lorentz transformation is determined by its action on
  Lorentz vectors.

## iii. Table of contents

- A. The Minkowski metric in components
- B. Lorentz transformations fixing a basis vector
- C. Faithfulness of the action on Lorentz vectors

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

/-!

## B. Lorentz transformations fixing a basis vector

-/

open Lorentz.Vector

/-- A Lorentz transformation fixes a time or space basis vector exactly when the corresponding
column of its matrix equals that of the identity. -/
lemma smul_basis_eq_basis_iff (ν : Fin 1 ⊕ Fin d) (Λ : LorentzGroup d) :
    Λ • basis ν = basis ν ↔ ∀ μ, Λ.1 μ ν = if ν = μ then 1 else 0 := by
  constructor
  · intro h μ
    simpa [smul_eq_sum, basis_apply] using congrArg (fun p : Lorentz.Vector d => p μ) h
  · intro h
    ext μ
    simp [smul_eq_sum, basis_apply, h]

/-- A Lorentz transformation that fixes a time or space basis vector also has the corresponding
row of its matrix equal to that of the identity. -/
lemma val_apply_eq_of_smul_basis_eq (ν : Fin 1 ⊕ Fin d) (Λ : LorentzGroup d)
    (h : Λ • basis ν = basis ν) (μ : Fin 1 ⊕ Fin d) :
    Λ.1 ν μ = if ν = μ then 1 else 0 := by
  have hinv : Λ⁻¹ • basis ν = basis ν := by
    conv_lhs => rw [← h]
    exact inv_smul_smul Λ _
  have hμ := (smul_basis_eq_basis_iff ν Λ⁻¹).1 hinv μ
  simp only [inv_eq_dual, minkowskiMatrix.dual_apply] at hμ
  have key : Λ.1 ν μ = minkowskiMatrix μ μ * (minkowskiMatrix μ μ * Λ.1 ν μ *
      minkowskiMatrix ν ν) * minkowskiMatrix ν ν := by
    linear_combination (-(Λ.1 ν μ) * minkowskiMatrix ν ν * minkowskiMatrix ν ν) *
      minkowskiMatrix.η_apply_mul_η_apply_diag μ -
      Λ.1 ν μ * minkowskiMatrix.η_apply_mul_η_apply_diag ν
  rw [key, hμ]
  split_ifs with hνμ
  · subst hνμ
    rw [mul_one, minkowskiMatrix.η_apply_mul_η_apply_diag]
  · simp

/-!

## C. Faithfulness of the action on Lorentz vectors

-/

/-- Two Lorentz transformations that act in the same way on every Lorentz vector are equal. -/
instance instFaithfulSMulVector : FaithfulSMul (LorentzGroup d) (Lorentz.Vector d) where
  eq_of_smul_eq_smul {Λ Λ'} h := Subtype.ext <| Matrix.ext fun μ ν => by
    simpa [smul_eq_sum, basis_apply] using
      congrArg (fun p : Lorentz.Vector d => p μ) (h (basis ν))

end LorentzGroup
