/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Weyl.Metric
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.ConjTranspose
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
/-!

# The spinor metric, the second Pauli matrix and complex conjugation

## i. Overview

Physlib's spinor metric `Fermion.metricRaw`, often written `ε` in the literature, raises and
lowers the indices of two-component Weyl spinors. It is the antisymmetric matrix
`!![0, 1; -1, 0]`. The second Pauli matrix `σ (Sum.inr 1)` is antisymmetric too, and the two
differ only by a factor `-Complex.I`. In this module we record this relation, and how the spinor
metric acts under complex conjugation. The relation lets results about the spinor metric, such as
its invariance under `SL(2, ℂ)`, be used for the Pauli matrix.

The spinor metric is real and squares to minus the identity. A real four-vector `v` gives two
matrices, `∑ μ, v μ • σ μ` and `∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ`. In the literature they
are written `v⁰ + v⃗·σ⃗` and `v⁰ - v⃗·σ⃗`. Parity exchanges these two matrices. The spinor metric
relates each to the complex conjugate `.map star` of the other.
These matrices are the two blocks of the Dirac slash `v̸` in the Weyl basis.

## ii. Key results

- `Fermion.pauliMatrix_inr_one_eq_smul_metricRaw` : the second Pauli matrix is `-Complex.I`
  times the spinor metric.
- `Fermion.metricRaw_mul_metricRaw` : the spinor metric squares to minus the identity.
- `Fermion.metricRaw_mul_map_star_sum_smul_pauliMatrix` : for a four-vector `v`, `metricRaw`
  times the complex conjugate of `∑ μ, v μ • σ μ` is
  `(∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ) * metricRaw`.
- `Fermion.metricRaw_mul_map_star_sum_minkowskiMatrix_mul_smul_pauliMatrix` : for a four-vector
  `v`, `metricRaw` times the complex conjugate of `∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ` is
  `(∑ μ, v μ • σ μ) * metricRaw`.

## iii. Table of contents

- A. The second Pauli matrix
- B. The spinor metric and complex conjugation

## iv. References

* Steane, An introduction to spinors, section III, equations (42) and (43), the spinor Minkowski
  metric `ε` and its Lorentz invariance.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E42>. [ref: steane2013_spinors]
* Steane, An introduction to spinors, section IV.B, equation (65), where `ε` equals
  `exp(i (π/2) σ_y)`. This is `i` times the second Pauli matrix, written `σ_y` there.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S4.SS2>. [ref: steane2013_spinors]
* Steane, An introduction to spinors, section IV.C, raising and lowering spinor indices with the
  matrix `ε`. <https://ar5iv.labs.arxiv.org/html/1312.3824#S4.SS3>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Fermion

open PauliMatrix

/-!

## A. The second Pauli matrix

-/

/-- The second Pauli matrix `σ (Sum.inr 1)` is `-Complex.I` times Physlib's spinor metric
`Fermion.metricRaw`, the matrix that raises and lowers Weyl spinor indices. -/
lemma pauliMatrix_inr_one_eq_smul_metricRaw :
    σ (Sum.inr 1) = (-Complex.I) • metricRaw := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [pauliMatrix, metricRaw]

/-!

## B. The spinor metric and complex conjugation

-/

/-- The spinor metric `metricRaw` squares to minus the identity. -/
lemma metricRaw_mul_metricRaw : metricRaw * metricRaw = -1 := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [metricRaw]

/-- The spinor metric `metricRaw` is its own complex conjugate `metricRaw.map star`. -/
lemma map_star_metricRaw : metricRaw.map star = metricRaw := by
  ext j k
  fin_cases j <;> fin_cases k <;> simp [metricRaw]

open Matrix in
lemma metricRaw_mulVec (v : Fin 2 → ℂ) : metricRaw *ᵥ v = ![v 1, -v 0] := by
  ext j
  fin_cases j <;> simp [metricRaw, mulVec, dotProduct]

open Matrix in
/-- Flipping a two-component spinor `v` twice, each time by taking the complex conjugate `star` and
multiplying by the spinor metric `metricRaw`, gives minus the spinor. -/
lemma metricRaw_mulVec_star_metricRaw_mulVec_star (v : Fin 2 → ℂ) :
    metricRaw *ᵥ star (metricRaw *ᵥ star v) = -v := by
  rw [star_mulVec_eq_map_star_mulVec, map_star_metricRaw, star_star, mulVec_mulVec,
    metricRaw_mul_metricRaw, neg_mulVec, one_mulVec]

open Matrix in
/-- The spinor metric `metricRaw` applied to the complex conjugate of the first basis spinor gives
minus the second basis spinor. -/
lemma metricRaw_mulVec_star_single_zero :
    metricRaw *ᵥ star (Pi.single 0 1 : Fin 2 → ℂ) = -Pi.single 1 1 := by
  ext j
  fin_cases j <;> simp [metricRaw, mulVec, dotProduct, Fin.sum_univ_two]

open Matrix in
/-- The spinor metric `metricRaw` applied to the complex conjugate of the second basis spinor gives
the first basis spinor. -/
lemma metricRaw_mulVec_star_single_one :
    metricRaw *ᵥ star (Pi.single 1 1 : Fin 2 → ℂ) = Pi.single 0 1 := by
  ext j
  fin_cases j <;> simp [metricRaw, mulVec, dotProduct, Fin.sum_univ_two]

/-- The spinor metric intertwines the complex conjugate of the Dirac slash block with a
positive spatial Pauli term with the block having a negative spatial Pauli term. -/
lemma metricRaw_mul_map_star_sum_smul_pauliMatrix (v : Lorentz.Vector) :
    metricRaw * (∑ μ, v μ • σ μ).map star =
      (∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ) * metricRaw := by
  ext j k
  fin_cases j <;> fin_cases k <;>
    simp [Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.mul_apply, Fin.sum_univ_two, metricRaw,
      pauliMatrix_inl_zero_eq_one, pauliMatrix_inr_zero, pauliMatrix_inr_one, pauliMatrix_inr_two,
      minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i]

/-- The spinor metric intertwines the complex conjugate of the Dirac slash block with a
negative spatial Pauli term with the block having a positive spatial Pauli term. -/
lemma metricRaw_mul_map_star_sum_minkowskiMatrix_mul_smul_pauliMatrix (v : Lorentz.Vector) :
    metricRaw * (∑ μ, (minkowskiMatrix μ μ * v μ) • σ μ).map star =
      (∑ μ, v μ • σ μ) * metricRaw := by
  simpa only [LorentzGroup.parity_smul_apply, ← mul_assoc,
    minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul] using
    metricRaw_mul_map_star_sum_smul_pauliMatrix ((LorentzGroup.parity : LorentzGroup 3) • v)

end Fermion
