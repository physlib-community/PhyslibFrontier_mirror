/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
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

## ii. Key results

* `gibbsDensityMatrix` is the Gibbs density matrix in the energy eigenbasis.
* `gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix` writes it as `e^{-βH} / Z`.
* `gibbsDensityMatrix_posSemidef` and `trace_gibbsDensityMatrix` show that it is a density
  matrix.
* `trace_gibbsDensityMatrix_mul_hamiltonianMatrix` shows that the thermal expectation value of
  the Hamiltonian is the mean energy.

## iii. Table of contents

- A. The Gibbs density matrix
- B. The Gibbs density matrix is a quantum state
- C. Thermal expectation values

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.1)](https://arxiv.org/html/math-ph/0204023v1#S2.E1) (the Gibbs density matrix,
  here without chemical potentials) and
  [equation (2.2)](https://arxiv.org/html/math-ph/0204023v1#S2.E2) (thermal expectations as
  traces). [ref: birke_frohlich_kms]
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

end CanonicalEnsemble
