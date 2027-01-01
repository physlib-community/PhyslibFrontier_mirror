/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HamiltonianMatrix

/-!
# The canonical ensemble of a Hermitian Hamiltonian

## i. Overview

A quantum system with finitely many levels has a Hamiltonian `H`, a Hermitian matrix. It is
diagonal only in a basis of energy eigenstates. The spectral theorem provides this basis. It gives
a unitary matrix `U` with `H = U D U†`. Here `D` is the diagonal matrix of the eigenvalues of `H`.

The canonical ensemble of `H` has one microstate for each energy eigenstate, with the eigenvalue of
`H` as its energy. Its Hamiltonian matrix is `D`. So the matrix of `H` itself is `U D U†`, and the
exponential `e^{cH}` of a multiple of `H` is `U e^{cD} U†`. This reduces statements about an
arbitrary Hermitian Hamiltonian to the ensemble, where the Hamiltonian is diagonal.

## ii. Key results

* `Matrix.IsHermitian.canonicalEnsemble` is the canonical ensemble of the energy eigenstates of a
  Hermitian Hamiltonian.
* `Matrix.IsHermitian.eq_eigenvectorUnitary_mul_hamiltonianMatrix_mul_star` writes the Hamiltonian
  as `U D U†`.
* `Matrix.IsHermitian.exp_smul_eq` writes the exponential of a multiple of the Hamiltonian as
  `U e^{cD} U†`.
* `Matrix.IsHermitian.trace_exp_smul_eq_partitionFunction` says that the trace of `e^{-βH}` is the
  partition function of the ensemble.

## iii. Table of contents

- A. The ensemble of energy eigenstates
- B. Diagonalization of the Hamiltonian
- C. The partition function

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.1)](https://arxiv.org/html/math-ph/0204023v1#S2.E1) (a finite system with a
  Hamiltonian `H` and its thermal expectations as traces). [ref: birke_frohlich_kms]
* Wikipedia contributors, Spectral theorem, section "Hermitian maps and Hermitian matrices"
  (diagonalization of a Hermitian matrix by a unitary matrix).
  <https://en.wikipedia.org/wiki/Spectral_theorem#Hermitian_maps_and_Hermitian_matrices>.
  [ref: wikipedia_spectral_theorem]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open MeasureTheory Temperature

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

/-! ## A. The ensemble of energy eigenstates -/

/-- The canonical ensemble of the energy eigenstates of a Hermitian Hamiltonian. Each eigenstate is
a microstate, with the corresponding eigenvalue of the Hamiltonian as its energy. -/
def canonicalEnsemble : CanonicalEnsemble ι where
  energy := hH.eigenvalues
  dof := 0
  energy_measurable := measurable_of_finite _
  μ := Measure.count

instance : CanonicalEnsemble.IsFinite hH.canonicalEnsemble where
  μ_eq_count := rfl
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

/-- The energy of a microstate of the canonical ensemble of a Hermitian Hamiltonian is the
corresponding eigenvalue of the Hamiltonian. -/
@[simp] lemma energy_canonicalEnsemble (i : ι) : hH.canonicalEnsemble.energy i = hH.eigenvalues i :=
  rfl

/-! ## B. Diagonalization of the Hamiltonian -/

/-- A Hermitian Hamiltonian is `U D U†`, where `D` is the diagonal Hamiltonian matrix of the
ensemble of its energy eigenstates and `U` the unitary matrix whose columns are the eigenstates. -/
lemma eq_eigenvectorUnitary_mul_hamiltonianMatrix_mul_star :
    H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) * hH.canonicalEnsemble.hamiltonianMatrix *
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  conv_lhs => rw [hH.spectral_theorem]
  rfl

/-- The exponential of a multiple `c` of a Hermitian Hamiltonian is `U e^{cD} U†`, with `D` the
diagonal Hamiltonian matrix of the ensemble of its energy eigenstates and `U` the unitary matrix
whose columns are the eigenstates. -/
lemma exp_smul_eq (c : ℂ) :
    NormedSpace.exp (c • H) = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      NormedSpace.exp (c • hH.canonicalEnsemble.hamiltonianMatrix) *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  have hU : (hH.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ =
      star (hH.eigenvectorUnitary : Matrix ι ι ℂ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self _)
  have hc : c • H = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      (c • hH.canonicalEnsemble.hamiltonianMatrix) *
        (hH.eigenvectorUnitary : Matrix ι ι ℂ)⁻¹ := by
    rw [hU, Matrix.mul_smul, Matrix.smul_mul,
      ← hH.eq_eigenvectorUnitary_mul_hamiltonianMatrix_mul_star]
  rw [hc, Matrix.exp_conj _ _ Unitary.isUnit_coe, hU]

/-! ## C. The partition function -/

/-- The trace of the Boltzmann factor `e^{-βH}` of a Hermitian Hamiltonian `H` is the partition
function of the ensemble of its energy eigenstates. -/
lemma trace_exp_smul_eq_partitionFunction (kB : BoltzmannConstant) (T : Temperature) :
    (NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • H)).trace =
      (hH.canonicalEnsemble.partitionFunction kB T : ℂ) := by
  rw [exp_smul_eq hH, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, Matrix.one_mul,
    CanonicalEnsemble.trace_exp_smul_hamiltonianMatrix]

end Matrix.IsHermitian
