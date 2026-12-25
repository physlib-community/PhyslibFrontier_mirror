/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.FiniteTarget
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HamiltonianMatrix

/-!
# Finite quantum system of a canonical ensemble

## i. Overview

A canonical ensemble with finitely many microstates describes a quantum system with one
energy eigenstate per microstate. Its Hilbert space has the microstates as an orthonormal
basis, and its Hamiltonian is `hamiltonianMatrix` acting in that basis.

This connects the ensemble to Physlib's finite-dimensional quantum systems and their unitary
time evolution.

## ii. Key results

* `toFiniteTarget` is the finite-dimensional quantum system of the ensemble.
* `toFiniteTarget_timeEvolution` gives its time evolution operator as an exponential of the
  Hamiltonian matrix.

## iii. Table of contents

- A. Finite quantum system
- B. Time evolution operator

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the operators `e^{-itH}`
  which evolve a finite system with Hamiltonian `H` in time, in units with `ℏ = 1`).
  [ref: birke_frohlich_kms]
-/

@[expose] public section

namespace CanonicalEnsemble

open Constants QuantumMechanics

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)

/-! ## A. Finite quantum system -/

/-- The finite-dimensional quantum system of the ensemble. Its Hilbert space has one
orthonormal basis vector per microstate, and its Hamiltonian acts by `hamiltonianMatrix`. -/
noncomputable def toFiniteTarget : FiniteTarget (EuclideanSpace ℂ ι) (Fintype.card ι) where
  hdim := finrank_euclideanSpace
  Ham := Matrix.toEuclideanCLM (𝕜 := ℂ) 𝓒.hamiltonianMatrix
  Ham_selfAdjoint := by
    rw [isSelfAdjoint_iff, ← map_star, Matrix.star_eq_conjTranspose,
      𝓒.hamiltonianMatrix_isHermitian.eq]

/-- The Hamiltonian of the quantum system of the ensemble acts by `hamiltonianMatrix`. -/
@[simp] lemma toFiniteTarget_Ham :
    𝓒.toFiniteTarget.Ham = Matrix.toEuclideanCLM (𝕜 := ℂ) 𝓒.hamiltonianMatrix := rfl

/-! ## B. Time evolution operator -/

/-- The time evolution operator at time `t` acts by the matrix `e^{-itH/ℏ}`, where `H` is the
Hamiltonian matrix. -/
lemma toFiniteTarget_timeEvolution (t : ℝ) :
    𝓒.toFiniteTarget.timeEvolution t = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (NormedSpace.exp (-(Complex.I * t / ℏ) • 𝓒.hamiltonianMatrix)) := by
  have hcont : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [FiniteTarget.timeEvolution_eq_exp, toFiniteTarget_Ham, ← map_smul]
  open scoped Matrix.Norms.Operator in
  rw [← NormedSpace.map_exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) hcont]
  congr 3
  ring

end CanonicalEnsemble
