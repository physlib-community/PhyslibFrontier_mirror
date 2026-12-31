/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.Matrix.KroneckerPi
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HamiltonianMatrix

/-!
# Gibbs density matrix

## i. Overview

At temperature `T`, a canonical ensemble with finitely many microstates is in the quantum state
given by the Gibbs density matrix `ρ = e^{-βH} / Z`. Here `H` is the Hamiltonian, `β` the inverse
temperature and `Z` the partition function. In the energy eigenbasis, labelled by the
microstates, `ρ` is diagonal. Its diagonal entries are the Boltzmann probabilities of the
microstates.

The thermal expectation value of an observable `A` is `Tr(ρ A)`. Only the diagonal matrix
elements of `A` contribute, each weighted by the probability of its microstate. For the
Hamiltonian this gives the mean energy of the ensemble.

For two independent systems at the same temperature the Boltzmann probabilities multiply, so the
Gibbs density matrix of the combined system is the Kronecker product `ρ ⊗ₖ ρ₁` of the two Gibbs
density matrices. The two systems are then uncorrelated. The thermal expectation value of
`A ⊗ₖ B`, for an operator `A` of the first system and `B` of the second, is the product of the
thermal expectation values of `A` and `B`.

## ii. Key results

* `gibbsDensityMatrix` is the Gibbs density matrix in the energy eigenbasis.
* `gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix` writes it as `e^{-βH} / Z`.
* `gibbsDensityMatrix_posSemidef` and `trace_gibbsDensityMatrix` show that it is a density
  matrix.
* `trace_gibbsDensityMatrix_mul_hamiltonianMatrix` shows that the thermal expectation value of
  the Hamiltonian is the mean energy.
* `gibbsDensityMatrix_add` writes the Gibbs density matrix of two independent systems as a
  Kronecker product.
* `trace_gibbsDensityMatrix_mul_kronecker` shows that two independent systems in thermal
  equilibrium are uncorrelated.

## iii. Table of contents

- A. The Gibbs density matrix
- B. The Gibbs density matrix is a quantum state
- C. Thermal expectation values
- D. Two independent systems
- E. Independent copies

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.1)](https://arxiv.org/html/math-ph/0204023v1#S2.E1) (the Gibbs density matrix,
  here without chemical potentials) and
  [equation (2.2)](https://arxiv.org/html/math-ph/0204023v1#S2.E2) (thermal expectations as
  traces). [ref: birke_frohlich_kms]
* Wikipedia contributors, Partition function (statistical mechanics), section "Partition
  functions of subsystems" (the partition function of independent subsystems is the product of
  theirs).
  <https://en.wikipedia.org/wiki/Partition_function_(statistical_mechanics)#Partition_functions_of_subsystems>.
  [ref: wikipedia_partition_function]
-/

@[expose] public section

namespace CanonicalEnsemble

open scoped ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The Gibbs density matrix -/

/-- The Gibbs density matrix of the ensemble at temperature `T`, in the energy eigenbasis. Its
diagonal entries are the Boltzmann probabilities of the microstates. -/
noncomputable def gibbsDensityMatrix : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (𝓒.probability kB T i : ℂ)

/-- The Gibbs density matrix is the Boltzmann factor `e^{-βH}` divided by the partition
function, where `H` is the Hamiltonian and `β` the inverse temperature. -/
lemma gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix [IsFinite 𝓒] :
    𝓒.gibbsDensityMatrix kB T = ((𝓒.partitionFunction kB T : ℂ))⁻¹ •
      NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • 𝓒.hamiltonianMatrix) := by
  rw [exp_smul_hamiltonianMatrix, ← Matrix.diagonal_smul, gibbsDensityMatrix,
    𝓒.partitionFunction_dof_zero kB T IsFinite.dof_eq_zero]
  congr 1
  funext i
  simp [probability, div_eq_inv_mul]

/-! ## B. The Gibbs density matrix is a quantum state -/

/-- The Gibbs density matrix is positive semidefinite, because the probabilities of the
microstates are not negative. -/
lemma gibbsDensityMatrix_posSemidef [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] :
    (𝓒.gibbsDensityMatrix kB T).PosSemidef :=
  Matrix.PosSemidef.diagonal fun i => ⟨𝓒.probability_nonneg_finite kB T i, rfl⟩

/-- The Gibbs density matrix has trace one, because the probabilities of the microstates add up
to one. -/
@[simp] lemma trace_gibbsDensityMatrix [MeasurableSingletonClass ι] [IsFinite 𝓒] [Nonempty ι] :
    (𝓒.gibbsDensityMatrix kB T).trace = 1 := by
  simp [gibbsDensityMatrix, Matrix.trace, ← Complex.ofReal_sum, 𝓒.sum_probability_eq_one kB T]

/-! ## C. Thermal expectation values -/

/-- The thermal expectation value of an observable is the average of its diagonal matrix elements
in the energy eigenbasis, weighted by the probabilities of the microstates. -/
lemma trace_gibbsDensityMatrix_mul (A : Matrix ι ι ℂ) :
    (𝓒.gibbsDensityMatrix kB T * A).trace = ∑ i, (𝓒.probability kB T i : ℂ) * A i i := by
  simp [gibbsDensityMatrix, Matrix.trace, Matrix.diagonal_mul]

/-- The thermal expectation value of the Hamiltonian is the mean energy of the ensemble. -/
lemma trace_gibbsDensityMatrix_mul_hamiltonianMatrix [MeasurableSingletonClass ι] [IsFinite 𝓒] :
    (𝓒.gibbsDensityMatrix kB T * 𝓒.hamiltonianMatrix).trace = (𝓒.meanEnergy kB T : ℂ) := by
  rw [trace_gibbsDensityMatrix_mul, meanEnergy_of_fintype]
  simp [mul_comm]

/-! ## D. Two independent systems -/

open scoped Kronecker

variable {ι1 : Type} [DecidableEq ι1] [MeasurableSpace ι1] (𝓒1 : CanonicalEnsemble ι1)

omit [Fintype ι] in
/-- The Gibbs density matrix of two independent systems at a common temperature is the Kronecker
product of their Gibbs density matrices. -/
lemma gibbsDensityMatrix_add :
    (𝓒 + 𝓒1).gibbsDensityMatrix kB T = 𝓒.gibbsDensityMatrix kB T ⊗ₖ 𝓒1.gibbsDensityMatrix kB T := by
  rw [gibbsDensityMatrix, gibbsDensityMatrix, gibbsDensityMatrix,
    Matrix.diagonal_kronecker_diagonal]
  congr 1
  funext i
  simp [probability_add]

variable [Fintype ι1]

/-- For two independent systems at a common temperature, the thermal expectation value of the
Kronecker product `A ⊗ₖ B`, for an operator `A` of the first system and `B` of the second, is the
product of the thermal expectation values of `A` and `B`. -/
lemma trace_gibbsDensityMatrix_mul_kronecker (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ) :
    ((𝓒 + 𝓒1).gibbsDensityMatrix kB T * (A ⊗ₖ B)).trace =
      (𝓒.gibbsDensityMatrix kB T * A).trace * (𝓒1.gibbsDensityMatrix kB T * B).trace := by
  rw [gibbsDensityMatrix_add, ← Matrix.mul_kronecker_mul, Matrix.trace_kronecker]

/-! ## E. Independent copies -/

open Matrix

variable {n : ℕ}

omit [Fintype ι] in
/-- The Gibbs density matrix of independent copies is the tensor power of the
single-copy Gibbs density matrix. -/
lemma gibbsDensityMatrix_nsmul (n : ℕ) :
    (nsmul n 𝓒).gibbsDensityMatrix kB T =
      kroneckerPi (fun _ : Fin n => 𝓒.gibbsDensityMatrix kB T) := by
  simp only [gibbsDensityMatrix, kroneckerPi_diagonal, probability_nsmul, Complex.ofReal_prod]

/-- Thermal traces of products of local operators factorize over independent copies. -/
lemma trace_gibbsDensityMatrix_mul_kroneckerPi (A : Fin n → Matrix ι ι ℂ) :
    ((nsmul n 𝓒).gibbsDensityMatrix kB T * kroneckerPi A).trace =
      ∏ k, (𝓒.gibbsDensityMatrix kB T * A k).trace := by
  rw [gibbsDensityMatrix_nsmul, ← kroneckerPi_mul, trace_kroneckerPi]

end CanonicalEnsemble
