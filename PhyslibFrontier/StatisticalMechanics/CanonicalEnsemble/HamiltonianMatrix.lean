/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Matrix.Diagonal

/-!
# Hamiltonian matrix of a canonical ensemble

## i. Overview

A canonical ensemble with finitely many microstates can be read as a quantum system with one
energy eigenstate for each microstate. These eigenstates form an orthonormal basis. In this
basis the Hamiltonian is diagonal, with the energy of each microstate on the diagonal. Two
microstates with the same energy give a degenerate energy level.

The Boltzmann factor `e^{-βH}` and the time evolution operator `e^{-itH/ℏ}` are exponentials of
multiples of the Hamiltonian `H`. So they are diagonal in the energy eigenbasis too.

## ii. Key results

* `hamiltonianMatrix` is the Hamiltonian in the energy eigenbasis.
* `hamiltonianMatrix_isHermitian` shows that it is self-adjoint.
* `exp_smul_hamiltonianMatrix` gives the exponential of a multiple of the Hamiltonian.

## iii. Table of contents

- A. The Hamiltonian matrix
- B. Exponentials of the Hamiltonian

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.1)](https://arxiv.org/html/math-ph/0204023v1#S2.E1) (the exponential of the
  Hamiltonian of a finite system in the Boltzmann factor) and
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (its exponentials in the
  time evolution). [ref: birke_frohlich_kms]
-/

@[expose] public section

namespace CanonicalEnsemble

variable {ι : Type} [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)

/-! ## A. The Hamiltonian matrix -/

/-- The Hamiltonian of the ensemble in its energy eigenbasis. It is diagonal, with the energy of
each microstate on the diagonal. -/
noncomputable def hamiltonianMatrix : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (𝓒.energy i : ℂ)

/-- The diagonal entry of the Hamiltonian for a microstate is the energy of that microstate. -/
@[simp] lemma hamiltonianMatrix_apply_self (i : ι) :
    𝓒.hamiltonianMatrix i i = (𝓒.energy i : ℂ) :=
  Matrix.diagonal_apply_eq (fun j => (𝓒.energy j : ℂ)) i

/-- The Hamiltonian is self-adjoint, since the energies are real. -/
lemma hamiltonianMatrix_isHermitian : 𝓒.hamiltonianMatrix.IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun i => Complex.conj_ofReal (𝓒.energy i))

/-! ## B. Exponentials of the Hamiltonian -/

variable [Fintype ι]

/-- The exponential of a multiple `c` of the Hamiltonian is diagonal in the energy eigenbasis,
with the exponential of `c` times the energy of each microstate on the diagonal. -/
lemma exp_smul_hamiltonianMatrix (c : ℂ) :
    NormedSpace.exp (c • 𝓒.hamiltonianMatrix) =
      Matrix.diagonal fun i => Complex.exp (c * 𝓒.energy i) := by
  rw [hamiltonianMatrix, ← Matrix.diagonal_smul, Matrix.exp_diagonal, Pi.exp_def]
  simp [Complex.exp_eq_exp_ℂ]

end CanonicalEnsemble
