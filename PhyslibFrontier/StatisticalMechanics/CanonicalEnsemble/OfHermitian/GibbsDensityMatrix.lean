/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Normed.Algebra.MatrixExponential
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.GibbsDensityMatrix
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.HeisenbergDynamics
public import PhyslibFrontier.Thermodynamics.Temperature.Basic

/-!
# The Gibbs density matrix of a Hermitian Hamiltonian

## i. Overview

A quantum system with finitely many levels and Hamiltonian `H`, a Hermitian matrix, is in thermal
equilibrium at the inverse temperature `β` in the Gibbs state. Its density matrix is
`e^{-βH} / Tr e^{-βH}`. The thermal expectation value of an observable `A` is `Tr(ρ A)`.

The formula makes sense for every real inverse temperature `β`. Negative values are the negative
absolute temperatures of spin systems. The Gibbs density matrix at `-β` is the one of the reversed
Hamiltonian `-H` at `β`. So we define the density matrix at a real `β`, and the density matrix at a
temperature is the one at the inverse temperature of that temperature.

The density matrix is positive semidefinite and has trace one. At a temperature it is `U ρ₀ U†`,
where `ρ₀` is the diagonal Gibbs density matrix of the ensemble of energy eigenstates and `U` the
unitary matrix of the eigenbasis. Thermal expectation values do not change in time. Moving an
observable across the density matrix shifts its time by the imaginary amount `iℏβ`, the KMS
condition. For a diagonal Hamiltonian it is the Gibbs density matrix of the ensemble.

## ii. Key results

* `Matrix.IsHermitian.gibbsDensityMatrixAt` is the Gibbs density matrix `e^{-βH} / Tr e^{-βH}` at a
  real inverse temperature `β`, and `Matrix.IsHermitian.gibbsDensityMatrix` is the one at a
  temperature.
* `Matrix.IsHermitian.gibbsDensityMatrixAt_posSemidef` and
  `Matrix.IsHermitian.trace_gibbsDensityMatrixAt` say that it is a density matrix.
* `Matrix.IsHermitian.trace_gibbsDensityMatrix_mul_heisenbergDynamics` says that thermal
  expectation values do not change in time.
* `Matrix.IsHermitian.trace_gibbsDensityMatrix_mul_self` says that the thermal expectation value of
  the Hamiltonian is the mean energy of the ensemble of its energy eigenstates.
* `Matrix.IsHermitian.kms_condition_at` is the KMS condition for the Gibbs state, with the imaginary
  time shift `iℏβ`.
* `Matrix.IsHermitian.gibbsDensityMatrixAt_zero` says that at infinite temperature it is the
  maximally mixed state.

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
* Wikipedia contributors, Negative temperature, section "Nuclear spins" (spin systems with negative
  absolute temperature). <https://en.wikipedia.org/wiki/Negative_temperature#Nuclear_spins>.
  [ref: wikipedia_negative_temperature]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open Constants Complex CanonicalEnsemble
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The Gibbs density matrix -/

/-- The Gibbs density matrix of the Hermitian Hamiltonian `H` at the real inverse temperature `β`.
It is `e^{-βH}` divided by its trace, and `β` may be negative. -/
def gibbsDensityMatrixAt (_hH : H.IsHermitian) (β : ℝ) : Matrix ι ι ℂ :=
  (NormedSpace.exp (-(β : ℂ) • H)).trace⁻¹ • NormedSpace.exp (-(β : ℂ) • H)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian at any real inverse temperature commutes
with the Hamiltonian. -/
lemma commute_gibbsDensityMatrixAt (β : ℝ) : Commute (hH.gibbsDensityMatrixAt β) H :=
  (((Commute.refl H).smul_left _).exp_left).smul_left _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian at any real inverse temperature is positive
semidefinite. -/
lemma gibbsDensityMatrixAt_posSemidef (β : ℝ) : (hH.gibbsDensityMatrixAt β).PosSemidef := by
  have hexp : (NormedSpace.exp (-(β : ℂ) • H)).PosSemidef :=
    Matrix.nonneg_iff_posSemidef.mp (IsSelfAdjoint.exp_nonneg
      (hH.smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint (-(β : ℂ)))).isSelfAdjoint)
  exact hexp.smul (inv_nonneg.mpr hexp.trace_nonneg)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian at any real inverse temperature has trace
one. -/
@[simp] lemma trace_gibbsDensityMatrixAt [Nonempty ι] (β : ℝ) :
    (hH.gibbsDensityMatrixAt β).trace = 1 := by
  have hexp : (NormedSpace.exp (-(β : ℂ) • H)).PosDef :=
    (hH.smul (by simp [isSelfAdjoint_iff] : IsSelfAdjoint (-(β : ℂ)))).exp_posDef
  rw [gibbsDensityMatrixAt, Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hexp.trace_pos.ne']

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- At infinite temperature the Gibbs density matrix is the maximally mixed state, whatever the
Hamiltonian. -/
@[simp] lemma gibbsDensityMatrixAt_zero :
    hH.gibbsDensityMatrixAt 0 = (Fintype.card ι : ℂ)⁻¹ • (1 : Matrix ι ι ℂ) := by
  simp [gibbsDensityMatrixAt]

/-- The Gibbs density matrix of the Hermitian Hamiltonian `H` at the temperature `T`, with
Boltzmann constant `kB`. It is the Gibbs density matrix at the inverse temperature of `T`. -/
def gibbsDensityMatrix : Matrix ι ι ℂ := hH.gibbsDensityMatrixAt (T.β kB)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
lemma gibbsDensityMatrixAt_β :
    hH.gibbsDensityMatrixAt (T.β kB) = hH.gibbsDensityMatrix kB T :=
  rfl

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian reversed in sign is the Gibbs density matrix
of the original Hamiltonian at minus the inverse temperature. -/
lemma gibbsDensityMatrix_neg :
    hH.neg.gibbsDensityMatrix kB T = hH.gibbsDensityMatrixAt (-(T.β kB : ℝ)) := by
  simp [gibbsDensityMatrix, gibbsDensityMatrixAt]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- At a nonnegative real inverse temperature the Gibbs density matrix of a Hermitian Hamiltonian is
the one at a temperature, and at a negative inverse temperature it is the one of the reversed
Hamiltonian at a temperature. -/
lemma exists_gibbsDensityMatrixAt_eq (β : ℝ) :
    ∃ (kB : BoltzmannConstant) (T : Temperature),
      (0 ≤ β ∧ (T.β kB : ℝ) = β ∧ hH.gibbsDensityMatrixAt β = hH.gibbsDensityMatrix kB T) ∨
      (β < 0 ∧ (T.β kB : ℝ) = -β ∧ hH.gibbsDensityMatrixAt β = hH.neg.gibbsDensityMatrix kB T) := by
  rcases le_or_gt 0 β with h | h
  · obtain ⟨T, hT⟩ := Temperature.exists_β_eq ⟨1, one_pos⟩ h
    exact ⟨_, T, Or.inl ⟨h, hT, by rw [← hT]; exact hH.gibbsDensityMatrixAt_β _ T⟩⟩
  · obtain ⟨T, hT⟩ := Temperature.exists_β_eq ⟨1, one_pos⟩ (neg_nonneg.mpr h.le)
    exact ⟨_, T, Or.inr ⟨h, hT, by rw [gibbsDensityMatrix_neg, hT, neg_neg]⟩⟩

/-- The Gibbs density matrix of a Hermitian Hamiltonian `H` is `U ρ U†`, with `ρ` the Gibbs density
matrix of the ensemble of its energy eigenstates and `U` the unitary matrix of the eigenbasis. -/
lemma gibbsDensityMatrix_eq_mul_mul_star :
    hH.gibbsDensityMatrix kB T = (hH.eigenvectorUnitary : Matrix ι ι ℂ) *
      hH.canonicalEnsemble.gibbsDensityMatrix kB T *
        star (hH.eigenvectorUnitary : Matrix ι ι ℂ) := by
  rw [gibbsDensityMatrix, gibbsDensityMatrixAt, hH.trace_exp_smul_eq_partitionFunction,
    hH.exp_smul_eq, gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix, Matrix.mul_smul,
    Matrix.smul_mul]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian has trace one. -/
@[simp] lemma trace_gibbsDensityMatrix [Nonempty ι] : (hH.gibbsDensityMatrix kB T).trace = 1 :=
  hH.trace_gibbsDensityMatrixAt _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian is positive semidefinite. -/
lemma gibbsDensityMatrix_posSemidef : (hH.gibbsDensityMatrix kB T).PosSemidef :=
  hH.gibbsDensityMatrixAt_posSemidef _

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian commutes with the Hamiltonian. -/
lemma commute_gibbsDensityMatrix : Commute (hH.gibbsDensityMatrix kB T) H :=
  hH.commute_gibbsDensityMatrixAt _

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
/-- The Gibbs density matrix of a Hermitian Hamiltonian at a real inverse temperature is conserved
by the Heisenberg evolution of the Hamiltonian at every complex time. -/
@[simp] lemma heisenbergEvolution_gibbsDensityMatrixAt (β : ℝ) (z : ℂ) :
    hH.heisenbergEvolution z (hH.gibbsDensityMatrixAt β) = hH.gibbsDensityMatrixAt β :=
  hH.heisenbergEvolution_of_commute (hH.commute_gibbsDensityMatrixAt β) z

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Gibbs density matrix of a Hermitian Hamiltonian is conserved by the Heisenberg evolution of
the Hamiltonian at every complex time. -/
@[simp] lemma heisenbergEvolution_gibbsDensityMatrix (z : ℂ) :
    hH.heisenbergEvolution z (hH.gibbsDensityMatrix kB T) = hH.gibbsDensityMatrix kB T :=
  hH.heisenbergEvolution_gibbsDensityMatrixAt _ z

/-- The Gibbs density matrix of a Hermitian Hamiltonian is conserved by the Heisenberg dynamics of
the Hamiltonian. -/
@[simp] lemma heisenbergDynamics_gibbsDensityMatrix (t : ℝ) :
    hH.heisenbergDynamics t (hH.gibbsDensityMatrix kB T) = hH.gibbsDensityMatrix kB T :=
  hH.heisenbergDynamics_of_commute (hH.commute_gibbsDensityMatrix kB T) t

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The expectation value of an observable in the Gibbs density matrix of a Hermitian Hamiltonian
at a real inverse temperature does not depend on the complex time for which the Hamiltonian evolves
the observable. -/
lemma trace_gibbsDensityMatrixAt_mul_heisenbergEvolution (β : ℝ) (z : ℂ) (A : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrixAt β * hH.heisenbergEvolution z A).trace =
      (hH.gibbsDensityMatrixAt β * A).trace := by
  rw [← hH.trace_heisenbergEvolution z (hH.gibbsDensityMatrixAt β * A), map_mul,
    heisenbergEvolution_gibbsDensityMatrixAt]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The expectation value of an observable in the Gibbs density matrix of a Hermitian Hamiltonian
does not depend on the complex time for which the Hamiltonian evolves the observable. -/
lemma trace_gibbsDensityMatrix_mul_heisenbergEvolution (z : ℂ) (A : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * hH.heisenbergEvolution z A).trace =
      (hH.gibbsDensityMatrix kB T * A).trace :=
  hH.trace_gibbsDensityMatrixAt_mul_heisenbergEvolution _ z A

/-- The expectation value of an observable in the Gibbs density matrix of a Hermitian Hamiltonian
does not change under the Heisenberg dynamics of the Hamiltonian. -/
lemma trace_gibbsDensityMatrix_mul_heisenbergDynamics (t : ℝ) (A : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * hH.heisenbergDynamics t A).trace =
      (hH.gibbsDensityMatrix kB T * A).trace := by
  rw [heisenbergDynamics_eq_heisenbergEvolution, trace_gibbsDensityMatrix_mul_heisenbergEvolution]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Moving the Gibbs density matrix of a Hermitian Hamiltonian at a real inverse temperature `β`
from the left to the right of an observable evolves the observable for the imaginary time `iℏβ`. -/
lemma gibbsDensityMatrixAt_mul_eq_heisenbergEvolution_mul (β : ℝ) (A : Matrix ι ι ℂ) :
    hH.gibbsDensityMatrixAt β * A = hH.heisenbergEvolution (I * ℏ * β) A *
      hH.gibbsDensityMatrixAt β := by
  have hc : I * (I * ℏ * β) / ℏ = -(β : ℂ) := by
    field_simp [ℏ_ofReal_ne_zero]
    simp
  have hexp : NormedSpace.exp (-(-(β : ℂ)) • H) * NormedSpace.exp (-(β : ℂ) • H) = 1 := by
    rw [← Matrix.exp_add_of_commute _ _ (((Commute.refl H).smul_left _).smul_right _), ← add_smul,
      neg_neg, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [gibbsDensityMatrixAt, heisenbergEvolution_apply, hc, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, Matrix.mul_assoc, hexp]
  simp

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Moving the Gibbs density matrix of a Hermitian Hamiltonian from the left to the right of an
observable `A` evolves `A` for the imaginary time `iℏβ`, where `β` is the inverse temperature. -/
lemma gibbsDensityMatrix_mul_eq_heisenbergEvolution_mul (A : Matrix ι ι ℂ) :
    hH.gibbsDensityMatrix kB T * A =
      hH.heisenbergEvolution (I * ℏ * (T.β kB : ℝ)) A * hH.gibbsDensityMatrix kB T :=
  hH.gibbsDensityMatrixAt_mul_eq_heisenbergEvolution_mul _ A

/-- In a thermal correlation of two observables under a Hermitian Hamiltonian at a real inverse
temperature `β`, moving the first observable, evolved for a complex time, to the right of the
second shifts its time by `iℏβ`. -/
lemma kms_condition_at (β : ℝ) (z : ℂ) (A B : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrixAt β * (hH.heisenbergEvolution z A * B)).trace =
      (hH.gibbsDensityMatrixAt β * (B * hH.heisenbergEvolution (z + I * ℏ * β) A)).trace := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle (hH.gibbsDensityMatrixAt β) B,
    add_comm z, heisenbergEvolution_add, ← gibbsDensityMatrixAt_mul_eq_heisenbergEvolution_mul]

/-- In a thermal correlation of two observables under a Hermitian Hamiltonian, moving the first
observable, evolved for a complex time, to the right of the second shifts its time by `iℏβ`, where
`β` is the inverse temperature. -/
lemma kms_condition (z : ℂ) (A B : Matrix ι ι ℂ) :
    (hH.gibbsDensityMatrix kB T * (hH.heisenbergEvolution z A * B)).trace =
      (hH.gibbsDensityMatrix kB T *
        (B * hH.heisenbergEvolution (z + I * ℏ * (T.β kB : ℝ)) A)).trace :=
  hH.kms_condition_at _ z A B

/-! ## C. Diagonal Hamiltonians -/

/-- For the diagonal Hamiltonian matrix of an ensemble, the Gibbs density matrix of the
Hamiltonian is the Gibbs density matrix of the ensemble. -/
lemma gibbsDensityMatrix_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒] :
    𝓒.hamiltonianMatrix_isHermitian.gibbsDensityMatrix kB T = 𝓒.gibbsDensityMatrix kB T := by
  rw [gibbsDensityMatrix, gibbsDensityMatrixAt, 𝓒.trace_exp_smul_hamiltonianMatrix kB T,
    ← 𝓒.gibbsDensityMatrix_eq_smul_exp_hamiltonianMatrix]

end Matrix.IsHermitian
