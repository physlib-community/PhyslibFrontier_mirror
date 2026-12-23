/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SL2C.Basic
public import PhyslibFrontier.Relativity.Fermions.Weyl.Metric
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

## ii. Key results

- `Lorentz.SL2C.mul_pauliMatrix_inr_one_mul_transpose` : every `SL(2, ℂ)` matrix keeps the second
  Pauli matrix fixed under `M ↦ A M Aᵀ`.
- `Lorentz.SL2C.coe_toRestrictedLorentzGroup` : the two maps to the Lorentz group agree.

## iii. Table of contents

- A. The spinor metric
- B. The restricted Lorentz group

## iv. References

* None.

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

end SL2C

end Lorentz
