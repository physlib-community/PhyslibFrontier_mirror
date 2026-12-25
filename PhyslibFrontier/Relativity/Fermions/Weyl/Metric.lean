/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Fermions.Weyl.Metric
public import Physlib.Relativity.PauliMatrices.Basic
/-!

# The spinor metric and the second Pauli matrix

## i. Overview

Physlib's spinor metric `Fermion.metricRaw`, often written `ε` in the literature, raises and
lowers the indices of two-component Weyl spinors. It is the antisymmetric matrix
`!![0, 1; -1, 0]`. The second Pauli matrix `σ (Sum.inr 1)` is antisymmetric too, and the two
differ only by a factor `-Complex.I`. In this module we record this relation. It lets results
about the spinor metric, such as its invariance under `SL(2, ℂ)`, be used for the Pauli matrix.

## ii. Key results

- `Fermion.pauliMatrix_inr_one_eq_smul_metricRaw` : the second Pauli matrix is `-Complex.I`
  times the spinor metric.

## iii. Table of contents

- A. The second Pauli matrix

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

end Fermion
