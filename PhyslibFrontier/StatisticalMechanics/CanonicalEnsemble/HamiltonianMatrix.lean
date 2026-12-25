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

We interpret microstates as labels for an orthonormal energy eigenbasis.
Distinct microstates may have the same energy.

The Boltzmann factor and the time evolution operator are exponentials of multiples of the
Hamiltonian. In the energy eigenbasis they are diagonal.

## ii. Key results

* `hamiltonianMatrix` represents the energy observable in this basis.
* `hamiltonianMatrix_isHermitian` says that it is self-adjoint.
* `exp_smul_hamiltonianMatrix` computes the exponential of a multiple of the Hamiltonian.

## iii. Table of contents

- A. Hamiltonian matrix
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

/-! ## A. Hamiltonian matrix -/

/-- The Hamiltonian in the energy eigenbasis, with one eigenvalue per microstate. -/
noncomputable def hamiltonianMatrix : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (𝓒.energy i : ℂ)

/-- Each diagonal entry is the energy of the corresponding microstate. -/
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

/-- Exponentials of multiples `c` and `d` of the Hamiltonian multiply by adding `c` and `d`. -/
lemma exp_add_smul_hamiltonianMatrix (c d : ℂ) :
    NormedSpace.exp ((c + d) • 𝓒.hamiltonianMatrix) =
      NormedSpace.exp (c • 𝓒.hamiltonianMatrix) * NormedSpace.exp (d • 𝓒.hamiltonianMatrix) := by
  simp [exp_smul_hamiltonianMatrix, add_mul, Complex.exp_add]

/-- The exponentials of a multiple `c` of the Hamiltonian and of its negative are inverse to
each other. -/
lemma exp_smul_hamiltonianMatrix_mul_exp_neg_smul (c : ℂ) :
    NormedSpace.exp (c • 𝓒.hamiltonianMatrix) * NormedSpace.exp (-c • 𝓒.hamiltonianMatrix) = 1 := by
  rw [← exp_add_smul_hamiltonianMatrix]
  simp

/-- The exponentials of the negative of a multiple `c` of the Hamiltonian and of that multiple
are inverse to each other. -/
lemma exp_neg_smul_hamiltonianMatrix_mul_exp_smul (c : ℂ) :
    NormedSpace.exp (-c • 𝓒.hamiltonianMatrix) * NormedSpace.exp (c • 𝓒.hamiltonianMatrix) = 1 := by
  rw [← exp_add_smul_hamiltonianMatrix]
  simp

end CanonicalEnsemble
