/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Diagonal

/-!
# Hamiltonian matrix of a canonical ensemble

## i. Overview

We interpret microstates as labels for an orthonormal energy eigenbasis.
Distinct microstates may have the same energy.

## ii. Key results

* `hamiltonianMatrix` represents the energy observable in this basis.

## iii. Table of contents

- A. Hamiltonian matrix

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., [§2.1](https://arxiv.org/pdf/math-ph/0204023#page=4).
  [ref: birke_frohlich_kms]
-/

@[expose] public section

namespace CanonicalEnsemble

variable {ι : Type} [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)

/-! ## A. Hamiltonian matrix -/

/-- The Hamiltonian in the energy eigenbasis, with one eigenvalue per microstate. -/
noncomputable def hamiltonianMatrix : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (𝓒.energy i : ℂ)

/-- Each diagonal entry is the energy of the corresponding microstate. -/
@[simp] lemma hamiltonianMatrix_apply_self (i : ι) :
    𝓒.hamiltonianMatrix i i = (𝓒.energy i : ℂ) :=
  Matrix.diagonal_apply_eq (fun j => (𝓒.energy j : ℂ)) i

end CanonicalEnsemble
