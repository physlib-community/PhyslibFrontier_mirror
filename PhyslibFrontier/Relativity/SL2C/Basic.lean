/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.Fermions.Weyl.Metric
public import PhyslibFrontier.Relativity.PauliMatrices.SelfAdjoint
/-!

# Basic properties of `SL(2, ℂ)`

## i. Overview

Physlib's `SL(2, ℂ)` is the double cover of the restricted Lorentz group. Its matrices act on
two-component Weyl spinors. The second Pauli matrix `σ (Sum.inr 1)` is `-Complex.I` times the
spinor metric `Fermion.metricRaw`, which raises and lowers spinor indices. Its invariance under
`SL(2, ℂ)` is Physlib's `Fermion.comm_metricRaw`. We restate that invariance for the Pauli
matrix: every matrix `A` of determinant one satisfies `A σ (Sum.inr 1) Aᵀ = σ (Sum.inr 1)`.
The proof derives it from `Fermion.comm_metricRaw`, using
`Fermion.pauliMatrix_inr_one_eq_smul_metricRaw`, so the two statements agree. Physically,
raising and lowering spinor indices commutes with Lorentz transformations.

This is used for the little group of a spacelike four-momentum along the y axis. A matrix fixes
that momentum when `A σ (Sum.inr 1) Aᴴ = σ (Sum.inr 1)`. Comparing with
`A σ (Sum.inr 1) Aᵀ = σ (Sum.inr 1)` shows that its entries are real.

We also note that `toRestrictedLorentzGroup` is `toLorentzGroup`, with values in the restricted
Lorentz group.

Finally, we write the defining property of `toLorentzGroup A` for a whole four-vector `v`. The
matrix `A (v⁰ - v⃗·σ⃗) Aᴴ` is the matrix of the Lorentz-transformed four-vector. This is the form
used for the Lorentz covariance of the Dirac gamma matrices.

## ii. Key results

- `Lorentz.SL2C.mul_pauliMatrix_inr_one_mul_transpose` : every `SL(2, ℂ)` matrix keeps the second
  Pauli matrix fixed under `M ↦ A M Aᵀ`.
- `Lorentz.SL2C.coe_toRestrictedLorentzGroup` : the two maps to the Lorentz group agree.
- `Lorentz.SL2C.mul_sum_pauliSelfAdjoint'_mul_conjTranspose` : `A (v⁰ - v⃗·σ⃗) Aᴴ` is the matrix
  of the transformed four-vector.

## iii. Table of contents

- A. The spinor metric
- B. The restricted Lorentz group
- C. Four-vectors as Hermitian matrices

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for four-vectors written as Hermitian matrices and the action
  `M ↦ A M Aᴴ` of `SL(2, ℂ)` on them.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups PauliMatrix Matrix

/-!

## A. The spinor metric

-/

/-- Every `SL(2, ℂ)` matrix `A` keeps the second Pauli matrix fixed under `M ↦ A M Aᵀ`. The
second Pauli matrix is `-Complex.I` times Physlib's spinor metric `Fermion.metricRaw`, so this
is the Lorentz invariance of the spinor metric, `Fermion.comm_metricRaw`, written for the Pauli
matrix. -/
lemma mul_pauliMatrix_inr_one_mul_transpose (A : SL(2, ℂ)) :
    A.1 * σ (Sum.inr 1) * A.1ᵀ = σ (Sum.inr 1) := by
  have hA : A.1 * A.1⁻¹ = 1 := Matrix.mul_nonsing_inv _ (by simp)
  rw [Fermion.pauliMatrix_inr_one_eq_smul_metricRaw, Matrix.mul_smul, Matrix.smul_mul,
    Fermion.comm_metricRaw, mul_assoc, ← Matrix.transpose_mul, hA, Matrix.transpose_one, mul_one]

/-!

## B. The restricted Lorentz group

-/

/-- The restricted Lorentz transformation of an `SL(2, ℂ)` matrix `A`, viewed as a Lorentz
transformation, is `toLorentzGroup A`. -/
lemma coe_toRestrictedLorentzGroup (A : SL(2, ℂ)) :
    (toRestrictedLorentzGroup A : LorentzGroup 3) = toLorentzGroup A := rfl

/-!

## C. Four-vectors as Hermitian matrices

-/

/-- An `SL(2, ℂ)` matrix `A` sends the matrix `v⁰ - v⃗·σ⃗` of a four-vector `v` to
`A (v⁰ - v⃗·σ⃗) Aᴴ`. This is the matrix of the four-vector `toLorentzGroup A • v`. -/
lemma mul_sum_pauliSelfAdjoint'_mul_conjTranspose (A : SL(2, ℂ)) (v : Lorentz.Vector) :
    A.1 * (∑ μ, v μ • (pauliSelfAdjoint' μ).1) * A.1ᴴ =
      ∑ μ, (toLorentzGroup A • v) μ • (pauliSelfAdjoint' μ).1 := by
  have h (ν : Fin 1 ⊕ Fin 3) := congrArg Subtype.val (toSelfAdjointMap_basis (M := A) ν)
  simp only [toSelfAdjointMap_apply_coe, pauliBasis'_apply,
    AddSubmonoidClass.coe_finsetSum, selfAdjoint.val_smul] at h
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h,
    Finset.smul_sum, smul_smul, Lorentz.Vector.smul_eq_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [mul_comm]

end SL2C

end Lorentz
