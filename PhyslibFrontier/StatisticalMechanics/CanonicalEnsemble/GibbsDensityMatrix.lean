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

The finite canonical ensemble gives a quantum state in an energy eigenbasis.

## i. Overview

We label orthonormal energy eigenvectors by microstates, counting each vector separately
when energies coincide. With no chemical potentials, the normalized Boltzmann weights
are the diagonal entries of the density matrix. Taking the trace against an operator
then averages its diagonal entries, even if the operator mixes energy levels.

## ii. Key results

* `gibbsDensityMatrix_posSemidef` and `trace_gibbsDensityMatrix` verify the state conditions.
* `gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix` writes the state as the normalized
  Boltzmann factor of the Hamiltonian.
* `trace_gibbsDensityMatrix_mul_hamiltonianMatrix` recovers the canonical mean energy.

## iii. Table of contents

- A. Gibbs density matrix
- B. Thermal expectations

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

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒]
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. Gibbs density matrix -/

/-- The equilibrium density matrix in the energy eigenbasis at temperature `T`,
using Boltzmann constant `kB`. -/
noncomputable def gibbsDensityMatrix : Matrix ι ι ℂ :=
  Matrix.diagonal fun i => (𝓒.probability kB T i : ℂ)

/-- Nonnegative populations make the Gibbs density matrix positive semidefinite. -/
lemma gibbsDensityMatrix_posSemidef : (𝓒.gibbsDensityMatrix kB T).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  exact ⟨𝓒.probability_nonneg_finite kB T i, rfl⟩

/-- The Gibbs density matrix has unit trace. -/
@[simp] lemma trace_gibbsDensityMatrix : (𝓒.gibbsDensityMatrix kB T).trace = 1 := by
  simp [gibbsDensityMatrix, Matrix.trace, ← Complex.ofReal_sum, 𝓒.sum_probability_eq_one kB T]

omit [Nonempty ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix is the Boltzmann factor `e^{-βH}` divided by the partition
function, where `H` is the Hamiltonian and `β` the inverse temperature. -/
lemma gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix :
    𝓒.gibbsDensityMatrix kB T = ((𝓒.partitionFunction kB T : ℂ))⁻¹ •
      NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • 𝓒.hamiltonianMatrix) := by
  rw [exp_smul_hamiltonianMatrix, ← Matrix.diagonal_smul, gibbsDensityMatrix,
    𝓒.partitionFunction_dof_zero kB T IsFinite.dof_eq_zero]
  congr 1
  funext i
  simp [probability, div_eq_inv_mul]

/-! ## B. Thermal expectations -/

omit [Nonempty ι] [MeasurableSingletonClass ι] [IsFinite 𝓒] in
/-- Only diagonal matrix elements contribute to a thermal expectation in the energy basis. -/
lemma trace_gibbsDensityMatrix_mul (A : Matrix ι ι ℂ) :
    (𝓒.gibbsDensityMatrix kB T * A).trace = ∑ i, (𝓒.probability kB T i : ℂ) * A i i := by
  simp [gibbsDensityMatrix, Matrix.trace, Matrix.diagonal_mul]

omit [Nonempty ι] in
/-- The thermal expectation of the Hamiltonian agrees with the canonical mean energy. -/
lemma trace_gibbsDensityMatrix_mul_hamiltonianMatrix :
    (𝓒.gibbsDensityMatrix kB T * 𝓒.hamiltonianMatrix).trace =
      (𝓒.meanEnergy kB T : ℂ) := by
  rw [trace_gibbsDensityMatrix_mul, meanEnergy_of_fintype]
  simp [mul_comm]

end CanonicalEnsemble
