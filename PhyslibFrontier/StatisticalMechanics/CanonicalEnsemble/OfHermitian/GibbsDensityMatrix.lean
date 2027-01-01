/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.GibbsDensityMatrix
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.HeisenbergDynamics

/-!
# The Gibbs density matrix of a Hermitian Hamiltonian

## i. Overview

A quantum system with finitely many levels and Hamiltonian `H`, a Hermitian matrix, is in thermal
equilibrium at the inverse temperature `β` in the Gibbs state. Its density matrix is
`e^{-βH} / Tr e^{-βH}`. The thermal expectation value of an observable `A` is `Tr(ρ A)`.

The density matrix is `U ρ₀ U†`, where `ρ₀` is the diagonal Gibbs density matrix of the ensemble
of energy eigenstates and `U` the unitary matrix of the eigenbasis. So it has trace one and is
positive semidefinite. Thermal expectation values do not change in time. Moving an observable
across the density matrix shifts its time by the imaginary amount `iℏβ`, the KMS condition. For a
diagonal Hamiltonian it is the Gibbs density matrix of the ensemble.

## ii. Key results

* `Matrix.IsHermitian.gibbsDensityMatrix` is the Gibbs density matrix `e^{-βH} / Tr e^{-βH}`.
* `Matrix.IsHermitian.gibbsDensityMatrix_posSemidef` says that it is positive semidefinite.
* `Matrix.IsHermitian.trace_gibbsDensityMatrix_mul_heisenbergDynamics` says that thermal
  expectation values do not change in time.
* `Matrix.IsHermitian.trace_gibbsDensityMatrix_mul_self` says that the thermal expectation value of
  the Hamiltonian is the mean energy of the ensemble of its energy eigenstates.
* `Matrix.IsHermitian.kms_condition` is the KMS condition for the Gibbs state, with the imaginary
  time shift `iℏβ`.

## iii. Table of contents

- A. The Gibbs density matrix
- B. Thermal equilibrium in time
- C. Diagonal Hamiltonians

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equations (2.1) and (2.2)](https://arxiv.org/html/math-ph/0204023v1#S2.E2) (the Gibbs state
  of a finite system and its thermal expectations as traces). [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the KMS identity, in units
  with `ℏ = 1`). [ref: birke_frohlich_kms]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open Constants Complex CanonicalEnsemble
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The Gibbs density matrix -/

/-- The Gibbs density matrix of the Hermitian Hamiltonian `H` at the temperature `T`, with
Boltzmann constant `kB`. It is `e^{-βH}` divided by its trace, where `β` is the inverse
temperature. -/
def gibbsDensityMatrix (_hH : H.IsHermitian) : Matrix ι ι ℂ :=
  (NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • H)).trace⁻¹ •
    NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • H)

/-- The Gibbs density matrix of a Hermitian Hamiltonian `H` is `U ρ U†`, with `ρ` the Gibbs density
matrix of the ensemble of its energy eigenstates and `U` the unitary matrix of the eigenbasis. -/
lemma gibbsDensityMatrix_eq_mul_mul_star :
    hH.gibbsDensityMatrix kB T = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      hH.canonicalEnsemble.gibbsDensityMatrix kB T *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [gibbsDensityMatrix, hH.trace_exp_smul_eq_partitionFunction, hH.exp_smul_eq,
    gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix, Matrix.mul_smul, Matrix.smul_mul]

/-- The Gibbs density matrix of a Hermitian Hamiltonian has trace one. -/
@[simp] lemma trace_gibbsDensityMatrix [Nonempty ι] : (hH.gibbsDensityMatrix kB T).trace = 1 := by
  rw [gibbsDensityMatrix_eq_mul_mul_star, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul, CanonicalEnsemble.trace_gibbsDensityMatrix]

/-- The Gibbs density matrix of a Hermitian Hamiltonian is positive semidefinite. -/
lemma gibbsDensityMatrix_posSemidef [Nonempty ι] : (hH.gibbsDensityMatrix kB T).PosSemidef := by
  rw [gibbsDensityMatrix_eq_mul_mul_star]
  exact (hH.canonicalEnsemble.gibbsDensityMatrix_posSemidef kB T).mul_mul_conjTranspose_same _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian commutes with the Hamiltonian. -/
lemma commute_gibbsDensityMatrix : Commute (hH.gibbsDensityMatrix kB T) H :=
  (((Commute.refl H).smul_left _).exp_left).smul_left _

/-- The expectation value of a Hermitian Hamiltonian in its Gibbs density matrix is the mean energy
of the ensemble of its energy eigenstates. -/
lemma trace_gibbsDensityMatrix_mul_self :
    (hH.gibbsDensityMatrix kB T * H).trace = (hH.canonicalEnsemble.meanEnergy kB T : ℂ) := by
  have h1 : hH.gibbsDensityMatrix kB T =
      hH.eigenbasisStarAlgEquiv (hH.canonicalEnsemble.gibbsDensityMatrix kB T) :=
    hH.gibbsDensityMatrix_eq_mul_mul_star kB T
  have h2 : H = hH.eigenbasisStarAlgEquiv hH.canonicalEnsemble.hamiltonianMatrix :=
    hH.eq_eigenvectorUnitary_mul_hamiltonianMatrix_mul_star
  calc (hH.gibbsDensityMatrix kB T * H).trace
      = (hH.eigenbasisStarAlgEquiv (hH.canonicalEnsemble.gibbsDensityMatrix kB T) *
        hH.eigenbasisStarAlgEquiv hH.canonicalEnsemble.hamiltonianMatrix).trace := by
        rw [← h1, ← h2]
    _ = (hH.canonicalEnsemble.gibbsDensityMatrix kB T *
        hH.canonicalEnsemble.hamiltonianMatrix).trace := by
        rw [← map_mul, Matrix.trace_map]
    _ = _ := hH.canonicalEnsemble.trace_gibbsDensityMatrix_mul_hamiltonianMatrix kB T

/-! ## B. Thermal equilibrium in time -/

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian is conserved by the Heisenberg evolution of
the Hamiltonian at every complex time. -/
@[simp] lemma heisenbergEvolution_gibbsDensityMatrix (z : ℂ) :
    hH.heisenbergEvolution z (hH.gibbsDensityMatrix kB T) = hH.gibbsDensityMatrix kB T :=
  hH.heisenbergEvolution_of_commute (hH.commute_gibbsDensityMatrix kB T) z

/-- The Gibbs density matrix of a Hermitian Hamiltonian is conserved by the Heisenberg dynamics of
the Hamiltonian. -/
@[simp] lemma heisenbergDynamics_gibbsDensityMatrix (t : ℝ) :
    hH.heisenbergDynamics t (hH.gibbsDensityMatrix kB T) = hH.gibbsDensityMatrix kB T :=
  hH.heisenbergDynamics_of_commute (hH.commute_gibbsDensityMatrix kB T) t

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The expectation value of an observable in the Gibbs density matrix of a Hermitian Hamiltonian
does not depend on the complex time for which the Hamiltonian evolves the observable. -/
lemma trace_gibbsDensityMatrix_mul_heisenbergEvolution (z : ℂ) (A : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * hH.heisenbergEvolution z A).trace =
      (hH.gibbsDensityMatrix kB T * A).trace := by
  rw [← hH.trace_heisenbergEvolution z (hH.gibbsDensityMatrix kB T * A), map_mul,
    heisenbergEvolution_gibbsDensityMatrix]

/-- The expectation value of an observable in the Gibbs density matrix of a Hermitian Hamiltonian
does not change under the Heisenberg dynamics of the Hamiltonian. -/
lemma trace_gibbsDensityMatrix_mul_heisenbergDynamics (t : ℝ) (A : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * hH.heisenbergDynamics t A).trace =
      (hH.gibbsDensityMatrix kB T * A).trace := by
  rw [heisenbergDynamics_eq_heisenbergEvolution, trace_gibbsDensityMatrix_mul_heisenbergEvolution]

/-- Moving the Gibbs density matrix of a Hermitian Hamiltonian from the left to the right of an
observable `A` evolves `A` for the imaginary time `iℏβ`, where `β` is the inverse temperature. -/
lemma gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul (A : Matrix ι ι ℂ) :
    hH.gibbsDensityMatrix kB T * A =
      hH.heisenbergEvolution (I * ℏ * (T.β kB : ℝ)) A * hH.gibbsDensityMatrix kB T := by
  have h1 : hH.gibbsDensityMatrix kB T =
      hH.eigenbasisStarAlgEquiv (hH.canonicalEnsemble.gibbsDensityMatrix kB T) :=
    hH.gibbsDensityMatrix_eq_mul_mul_star kB T
  have hA : A = hH.eigenbasisStarAlgEquiv (hH.eigenbasisStarAlgEquiv.symm A) :=
    (StarAlgEquiv.apply_symm_apply _ _).symm
  generalize hH.eigenbasisStarAlgEquiv.symm A = B at hA
  subst hA
  rw [heisenbergEvolution_eq_eigenbasisStarAlgEquiv, StarAlgEquiv.symm_apply_apply, h1,
    ← map_mul, ← map_mul,
    hH.canonicalEnsemble.gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul kB T B]

/-- In a thermal correlation of two observables under a Hermitian Hamiltonian, moving the first
observable, evolved for a complex time, to the right of the second shifts its time by `iℏβ`, where
`β` is the inverse temperature. -/
lemma kms_condition (z : ℂ) (A B : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * (hH.heisenbergEvolution z A * B)).trace =
      (hH.gibbsDensityMatrix kB T *
        (B * hH.heisenbergEvolution (z + I * ℏ * (T.β kB : ℝ)) A)).trace := by
  rw [← mul_assoc, ← mul_assoc, Matrix.trace_mul_cycle (hH.gibbsDensityMatrix kB T) B, add_comm z,
    heisenbergEvolution_add, ← gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul]

/-! ## C. Diagonal Hamiltonians -/

/-- For the diagonal Hamiltonian matrix of an ensemble, the Gibbs density matrix of the
Hamiltonian is the Gibbs density matrix of the ensemble. -/
lemma gibbsDensityMatrix_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒] :
    𝓒.hamiltonianMatrix_isHermitian.gibbsDensityMatrix kB T = 𝓒.gibbsDensityMatrix kB T := by
  rw [gibbsDensityMatrix, 𝓒.trace_exp_smul_hamiltonianMatrix kB T,
    ← 𝓒.gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix]

end Matrix.IsHermitian
