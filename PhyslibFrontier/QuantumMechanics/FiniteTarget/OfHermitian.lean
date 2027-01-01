/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.FiniteTarget
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Finite quantum system of a Hermitian Hamiltonian

## i. Overview

A Hermitian matrix `H` is the Hamiltonian of a finite-dimensional quantum system in the sense of
Physlib, with the Euclidean space `ℂ^ι` as its Hilbert space. Its unitary time evolution operator is
the matrix exponential `e^{-itH/ℏ}`. An operator that commutes with the Hamiltonian commutes with
the time evolution.

## ii. Key results

* `Matrix.IsHermitian.toFiniteTarget` is the finite-dimensional quantum system of a Hermitian
  Hamiltonian.
* `Matrix.IsHermitian.toFiniteTarget_timeEvolution` gives its time evolution operator as the matrix
  exponential `e^{-itH/ℏ}`.
* `Matrix.IsHermitian.toEuclideanCLM_commute_timeEvolution` says that an operator commuting with
  the Hamiltonian commutes with the time evolution.

## iii. Table of contents

- A. Finite quantum system
- B. Time evolution operator

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the operators `e^{-itH}`
  which evolve a finite system with Hamiltonian `H` in time, in units with `ℏ = 1`).
  [ref: birke_frohlich_kms]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open Constants QuantumMechanics Complex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

/-! ## A. Finite quantum system -/

/-- The finite-dimensional quantum system of a Hermitian Hamiltonian `H`. Its Hilbert space is
`ℂ^ι`, and its Hamiltonian is the operator of the matrix `H`. -/
def toFiniteTarget : FiniteTarget (EuclideanSpace ℂ ι) (Fintype.card ι) where
  hdim := finrank_euclideanSpace
  Ham := Matrix.toEuclideanCLM (𝕜 := ℂ) H
  Ham_selfAdjoint := by
    rw [isSelfAdjoint_iff, ← map_star, Matrix.star_eq_conjTranspose, hH.eq]

/-- The Hamiltonian of the quantum system of a Hermitian matrix `H` is the operator of `H`. -/
@[simp] lemma toFiniteTarget_Ham :
    hH.toFiniteTarget.Ham = Matrix.toEuclideanCLM (𝕜 := ℂ) H := rfl

/-! ## B. Time evolution operator -/

/-- The time evolution operator of the quantum system of a Hermitian Hamiltonian `H` at time `t`
acts by the matrix `e^{-itH/ℏ}`. -/
lemma toFiniteTarget_timeEvolution (t : ℝ) :
    hH.toFiniteTarget.timeEvolution t = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (NormedSpace.exp (-(I * t / ℏ) • H)) := by
  have hcont : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  rw [FiniteTarget.timeEvolution_eq_exp, toFiniteTarget_Ham, ← map_smul]
  open scoped Matrix.Norms.Operator in
  rw [← NormedSpace.map_exp (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ)) hcont]
  congr 3
  ring

/-- An operator that commutes with the Hamiltonian of a finite quantum system commutes with its
time evolution. -/
lemma toEuclideanCLM_commute_timeEvolution {X : Matrix ι ι ℂ} (hX : Commute X H) (t : ℝ) :
    Commute (Matrix.toEuclideanCLM (𝕜 := ℂ) X) (hH.toFiniteTarget.timeEvolution t) := by
  rw [toFiniteTarget_timeEvolution]
  exact (hX.smul_right _).exp_right.map (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ))

end Matrix.IsHermitian
