/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.FiniteTarget.OfHermitian
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.GibbsDensityMatrix
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.ToFiniteTarget

/-!
# Heisenberg dynamics and the time evolution of a Hermitian Hamiltonian

## i. Overview

A Hermitian matrix `H` is the Hamiltonian of a finite-dimensional quantum system, with unitary
time evolution `e^{-itH/ℏ}`. The Heisenberg dynamics of `H` conjugates an observable by this
operator. The Gibbs density operator commutes with the time evolution, so in the Schrödinger
picture the equilibrium density operator is stationary.

For a diagonal Hamiltonian the quantum system is the one of the ensemble.

## ii. Key results

* `Matrix.IsHermitian.toEuclideanCLM_heisenbergDynamics` says that the Heisenberg dynamics
  conjugates an observable by the time evolution operator.
* `Matrix.IsHermitian.timeEvolution_mul_toEuclideanCLM_gibbsDensityMatrix_mul` says that the time
  evolution leaves the Gibbs density operator unchanged.
* `Matrix.IsHermitian.toFiniteTarget_hamiltonianMatrix` says that for a diagonal Hamiltonian the
  quantum system is the one of the ensemble.

## iii. Table of contents

- A. Heisenberg dynamics
- B. Thermal equilibrium
- C. Diagonal Hamiltonians

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the Heisenberg evolution of
  a finite system with Hamiltonian `H`, in units with `ℏ = 1`). [ref: birke_frohlich_kms]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open Constants Complex CanonicalEnsemble
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

/-! ## A. Heisenberg dynamics -/

/-- At a real time `t`, the Heisenberg dynamics of a Hermitian Hamiltonian conjugates the operator
of an observable `A` by the time evolution operator of the quantum system. -/
lemma toEuclideanCLM_heisenbergDynamics (t : ℝ) (A : Matrix ι ι ℂ) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (hH.heisenbergDynamics t A) =
      hH.toFiniteTarget.timeEvolution (-t) * Matrix.toEuclideanCLM (𝕜 := ℂ) A *
        hH.toFiniteTarget.timeEvolution t := by
  rw [toFiniteTarget_timeEvolution, toFiniteTarget_timeEvolution, ← map_mul, ← map_mul,
    heisenbergDynamics_apply]
  simp only [ofReal_neg, mul_neg, neg_div, neg_neg]

/-! ## B. Thermal equilibrium -/

variable (kB : BoltzmannConstant) (T : Temperature)

/-- The time evolution of the quantum system of a Hermitian Hamiltonian leaves the Gibbs density
operator unchanged. -/
lemma timeEvolution_mul_toEuclideanCLM_gibbsDensityMatrix_mul (t : ℝ) :
    hH.toFiniteTarget.timeEvolution t *
        Matrix.toEuclideanCLM (𝕜 := ℂ) (hH.gibbsDensityMatrix kB T) *
          hH.toFiniteTarget.timeEvolution (-t) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (hH.gibbsDensityMatrix kB T) := by
  have h := hH.toEuclideanCLM_heisenbergDynamics (-t) (hH.gibbsDensityMatrix kB T)
  rw [hH.heisenbergDynamics_of_commute (hH.commute_gibbsDensityMatrix kB T), neg_neg] at h
  exact h.symm

/-! ## C. Diagonal Hamiltonians -/

omit [MeasurableSingletonClass ι] in
/-- For the diagonal Hamiltonian matrix of an ensemble, the quantum system of the Hamiltonian is
the quantum system of the ensemble. -/
lemma toFiniteTarget_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) :
    𝓒.hamiltonianMatrix_isHermitian.toFiniteTarget = 𝓒.toFiniteTarget := rfl

end Matrix.IsHermitian
