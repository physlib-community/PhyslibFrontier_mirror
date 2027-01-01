/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Hamiltonian matrix of a canonical ensemble

## i. Overview

A canonical ensemble with finitely many microstates can be read as a quantum system with one
energy eigenstate for each microstate. These eigenstates form an orthonormal basis. In this
basis the Hamiltonian is diagonal, with the energy of each microstate on the diagonal. Two
microstates with the same energy give a degenerate energy level.

The Boltzmann factor `e^{-βH}` and the time evolution operator `e^{-itH/ℏ}` are exponentials of
multiples of the Hamiltonian `H`. So they are diagonal in the energy eigenbasis too.

Two independent systems, given by canonical ensembles `𝓒` and `𝓒1`, together form the ensemble
`𝓒 + 𝓒1`, whose microstates are pairs of microstates. An operator `A` of the first system and an
operator `B` of the second act together on the combined system as the Kronecker product `A ⊗ₖ B`.
The energy of the combined system is the sum of the two energies. So its Hamiltonian is
`H ⊗ₖ 1 + 1 ⊗ₖ H₁`, where `H` and `H₁` are the Hamiltonians of the first and second system.

## ii. Key results

* `hamiltonianMatrix` is the Hamiltonian in the energy eigenbasis.
* `hamiltonianMatrix_isHermitian` shows that it is self-adjoint.
* `exp_smul_hamiltonianMatrix` gives the exponential of a multiple of the Hamiltonian.
* `trace_exp_smul_hamiltonianMatrix` says that the trace of the Boltzmann factor is the partition
  function.
* `hamiltonianMatrix_add` writes the Hamiltonian of two independent systems as the sum of their
  Hamiltonians.

## iii. Table of contents

- A. The Hamiltonian matrix
- B. Exponentials of the Hamiltonian
- C. Two independent systems

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.1)](https://arxiv.org/html/math-ph/0204023v1#S2.E1) (the exponential of the
  Hamiltonian of a finite system in the Boltzmann factor) and
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (its exponentials in the
  time evolution). [ref: birke_frohlich_kms]
* Wikipedia contributors, Kronecker product, definition.
  <https://en.wikipedia.org/wiki/Kronecker_product#Definition>.
  [ref: wikipedia_kronecker_product]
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

/-- The trace of the Boltzmann factor `e^{-βH}` of a finite canonical ensemble is its partition
function, where `H` is the Hamiltonian matrix of the ensemble and `β` the inverse temperature. -/
lemma trace_exp_smul_hamiltonianMatrix [MeasurableSingletonClass ι] [IsFinite 𝓒]
    (kB : BoltzmannConstant) (T : Temperature) :
    (NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • 𝓒.hamiltonianMatrix)).trace =
      (𝓒.partitionFunction kB T : ℂ) := by
  rw [exp_smul_hamiltonianMatrix, Matrix.trace_diagonal, 𝓒.partitionFunction_of_fintype kB T,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.ofReal_exp]
  push_cast
  rfl

/-! ## C. Two independent systems -/

open scoped Kronecker

variable {ι1 : Type} [DecidableEq ι1] [MeasurableSpace ι1] (𝓒1 : CanonicalEnsemble ι1)

omit [Fintype ι] in
/-- The Hamiltonian of two independent systems is the sum of their Hamiltonians, each acting on
its own system. -/
lemma hamiltonianMatrix_add :
    (𝓒 + 𝓒1).hamiltonianMatrix = 𝓒.hamiltonianMatrix ⊗ₖ 1 + 1 ⊗ₖ 𝓒1.hamiltonianMatrix := by
  rw [hamiltonianMatrix, hamiltonianMatrix, hamiltonianMatrix, ← Matrix.diagonal_one,
    ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal, Matrix.diagonal_kronecker_diagonal,
    Matrix.diagonal_add]
  congr 1
  funext i
  simp

end CanonicalEnsemble
