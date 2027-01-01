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
positive semidefinite. Thermal expectation values do not change in time. For a diagonal
Hamiltonian it is the Gibbs density matrix of the ensemble.

## ii. Key results

* `Matrix.IsHermitian.gibbsDensityMatrix` is the Gibbs density matrix `e^{-βH} / Tr e^{-βH}`.
* `Matrix.IsHermitian.gibbsDensityMatrix_posSemidef` says that it is positive semidefinite.
* `Matrix.IsHermitian.trace_gibbsDensityMatrix_mul_heisenbergDynamics` says that thermal
  expectation values do not change in time.

## iii. Table of contents

- A. The Gibbs density matrix
- B. Diagonal Hamiltonians

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equations (2.1) and (2.2)](https://arxiv.org/html/math-ph/0204023v1#S2.E2) (the Gibbs state
  of a finite system and its thermal expectations as traces). [ref: birke_frohlich_kms]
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
/-- Conjugating the Gibbs density matrix of a Hermitian Hamiltonian `H` by the exponential `e^{cH}`
of a complex multiple `c` of `H` does not change it. -/
lemma exp_mul_gibbsDensityMatrix_mul_exp (c : ℂ) :
    NormedSpace.exp (c • H) * hH.gibbsDensityMatrix kB T * NormedSpace.exp (-c • H) =
      hH.gibbsDensityMatrix kB T := by
  have hc (a b : ℂ) :
      NormedSpace.exp (a • H) * NormedSpace.exp (b • H) = NormedSpace.exp ((a + b) • H) := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _), ← add_smul]
  rw [gibbsDensityMatrix, Matrix.mul_smul, Matrix.smul_mul,
    show NormedSpace.exp (c • H) * NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • H) =
      NormedSpace.exp ((-(T.β kB : ℝ) : ℂ) • H) * NormedSpace.exp (c • H) by rw [hc, hc, add_comm],
    Matrix.mul_assoc, hc, add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]

/-- The thermal expectation value of an observable does not change under the Heisenberg dynamics
of a Hermitian Hamiltonian. -/
lemma trace_gibbsDensityMatrix_mul_heisenbergDynamics (t : ℝ) (A : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * hH.heisenbergDynamics t A).trace =
      (hH.gibbsDensityMatrix kB T * A).trace := by
  have hF := exp_mul_gibbsDensityMatrix_mul_exp hH kB T (-(I * t / ℏ))
  rw [neg_neg] at hF
  rw [heisenbergDynamics_apply]
  generalize NormedSpace.exp ((I * t / ℏ) • H) = E at *
  generalize NormedSpace.exp (-(I * t / ℏ) • H) = F at *
  generalize hH.gibbsDensityMatrix kB T = ρ at *
  calc (ρ * (E * A * F)).trace = (ρ * (E * A) * F).trace := by simp only [Matrix.mul_assoc]
    _ = (F * (ρ * (E * A))).trace := Matrix.trace_mul_comm _ _
    _ = (F * ρ * E * A).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ * A).trace := by rw [hF]

/-! ## B. Diagonal Hamiltonians -/

/-- For the diagonal Hamiltonian matrix of an ensemble, the Gibbs density matrix of the
Hamiltonian is the Gibbs density matrix of the ensemble. -/
lemma gibbsDensityMatrix_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒] :
    𝓒.hamiltonianMatrix_isHermitian.gibbsDensityMatrix kB T = 𝓒.gibbsDensityMatrix kB T := by
  rw [gibbsDensityMatrix, 𝓒.trace_exp_smul_hamiltonianMatrix kB T,
    ← 𝓒.gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix]

end Matrix.IsHermitian
