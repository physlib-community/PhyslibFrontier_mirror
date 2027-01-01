/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Matrix.EigenbasisStarAlgEquiv
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HeisenbergDynamics
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.Basic
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.HeisenbergEvolution

/-!
# Heisenberg dynamics of a Hermitian Hamiltonian

## i. Overview

A quantum system with finitely many levels and Hamiltonian `H`, a Hermitian matrix, evolves in the
Heisenberg picture by `A ↦ e^{itH/ℏ} A e^{-itH/ℏ}`. Each evolution is a ⋆-automorphism of the
matrix algebra. The evolutions obey the group law. Every matrix moves continuously in time. So this
is a C⋆-dynamical system.

The matrix `H` is diagonal in an eigenbasis, and the unitary matrix `U` of the eigenbasis identifies
the matrices with the operators of the ensemble of energy eigenstates. There the dynamics is the
Heisenberg dynamics of the ensemble. We define the dynamics of `H` by carrying this dynamics along
the ⋆-isomorphism `A ↦ U A U†`, and show that it is given by the formula above.

## ii. Key results

* `Matrix.IsHermitian.heisenbergDynamics` is the Heisenberg dynamics of a Hermitian Hamiltonian.
* `Matrix.IsHermitian.heisenbergDynamics_apply` gives it as conjugation by `e^{itH/ℏ}`.
* `Matrix.IsHermitian.heisenbergDynamics_neg` says that reversing the sign of the Hamiltonian runs
  the dynamics backwards.
* `Matrix.IsHermitian.heisenbergDynamics_of_commute` says that an observable commuting with the
  Hamiltonian is conserved, in particular the energy (`heisenbergDynamics_self`).
* `Matrix.IsHermitian.heisenbergDynamics_hamiltonianMatrix` says that for a diagonal Hamiltonian
  it is the Heisenberg dynamics of the ensemble.

## iii. Table of contents

- A. The Heisenberg dynamics
- B. Conserved quantities
- C. Diagonal Hamiltonians

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the Heisenberg evolution of a
  finite system with Hamiltonian `H`, in units with `ℏ = 1`). [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [Chapter 2, Definition 2.7.1](https://doi.org/10.1007/978-3-662-02520-8_2) (C⋆-dynamical
  systems). [ref: bratteli_robinson_1]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open Constants Complex CanonicalEnsemble
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

/-! ## A. The Heisenberg dynamics -/

/-- The Heisenberg dynamics of a Hermitian Hamiltonian `H`. It carries the Heisenberg dynamics of
the ensemble of energy eigenstates to the matrices of the system. -/
def heisenbergDynamics : CStarDynamicalSystem (Matrix ι ι ℂ) :=
  hH.canonicalEnsemble.heisenbergDynamics.transport hH.eigenbasisStarAlgEquiv

/-- The Heisenberg dynamics of the Hamiltonian `H` evolves an observable `A` over the time `t` to
`e^{itH/ℏ} A e^{-itH/ℏ}`. -/
lemma heisenbergDynamics_apply (t : ℝ) (A : Matrix ι ι ℂ) :
    hH.heisenbergDynamics t A = NormedSpace.exp ((I * t / ℏ) • H) * A *
      NormedSpace.exp (-(I * t / ℏ) • H) := by
  rw [heisenbergDynamics, CStarDynamicalSystem.transport_apply, eigenbasisStarAlgEquiv_apply,
    eigenbasisStarAlgEquiv_symm_apply, CanonicalEnsemble.heisenbergDynamics_apply,
    heisenbergEvolution_eq_exp_mul_mul_exp, hH.exp_smul_eq, hH.exp_smul_eq]
  simp only [Matrix.mul_assoc]

/-- The Heisenberg dynamics of a Hermitian Hamiltonian at a real time `t` is its complex-time
Heisenberg evolution at `t`. -/
lemma heisenbergDynamics_eq_heisenbergEvolution (t : ℝ) (A : Matrix ι ι ℂ) :
    hH.heisenbergDynamics t A = hH.heisenbergEvolution t A := by
  rw [heisenbergDynamics_apply, heisenbergEvolution_apply]

/-- The Heisenberg dynamics of a Hermitian Hamiltonian is the Heisenberg dynamics of the ensemble of
energy eigenstates, with matrices in the energy eigenbasis written in the basis of the system. -/
lemma eigenbasisStarAlgEquiv_heisenbergDynamics (t : ℝ) (A : Matrix ι ι ℂ) :
    hH.eigenbasisStarAlgEquiv (hH.canonicalEnsemble.heisenbergDynamics t A) =
      hH.heisenbergDynamics t (hH.eigenbasisStarAlgEquiv A) :=
  (CStarDynamicalSystem.transport_apply_map _ _ t A).symm

/-- Reversing the sign of a Hermitian Hamiltonian runs its Heisenberg dynamics backwards. -/
lemma heisenbergDynamics_neg : hH.neg.heisenbergDynamics = hH.heisenbergDynamics.timeReversal := by
  ext t A
  rw [CStarDynamicalSystem.timeReversal_apply, hH.neg.heisenbergDynamics_eq_heisenbergEvolution,
    hH.heisenbergDynamics_eq_heisenbergEvolution, hH.heisenbergEvolution_neg]
  simp

/-! ## B. Conserved quantities -/

/-- An observable that commutes with a Hermitian Hamiltonian is conserved by its Heisenberg
dynamics. -/
lemma heisenbergDynamics_of_commute {X : Matrix ι ι ℂ} (hX : Commute X H) (t : ℝ) :
    hH.heisenbergDynamics t X = X := by
  rw [heisenbergDynamics_eq_heisenbergEvolution, hH.heisenbergEvolution_of_commute hX]

/-- The energy of a finite quantum system with a Hermitian Hamiltonian is conserved by its
Heisenberg dynamics. -/
@[simp] lemma heisenbergDynamics_self (t : ℝ) : hH.heisenbergDynamics t H = H :=
  hH.heisenbergDynamics_of_commute (Commute.refl H) t

/-! ## C. Diagonal Hamiltonians -/

/-- For the diagonal Hamiltonian matrix of an ensemble, the Heisenberg dynamics of the Hamiltonian
is the Heisenberg dynamics of the ensemble. -/
lemma heisenbergDynamics_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) :
    𝓒.hamiltonianMatrix_isHermitian.heisenbergDynamics = 𝓒.heisenbergDynamics := by
  ext t A
  rw [heisenbergDynamics_apply, CanonicalEnsemble.heisenbergDynamics_apply,
    heisenbergEvolution_eq_exp_mul_mul_exp]

end Matrix.IsHermitian
