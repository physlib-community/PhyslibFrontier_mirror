/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Matrix.EigenbasisStarAlgEquiv
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HeisenbergEvolution
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.Basic

/-!
# Heisenberg evolution of a Hermitian Hamiltonian at complex times

## i. Overview

A quantum system with finitely many levels and Hamiltonian `H`, a Hermitian matrix, evolves an
observable `A` in the Heisenberg picture to `e^{izH/ℏ} A e^{-izH/ℏ}`. The formula makes sense at
complex times `z`. It is conjugation by an invertible matrix, so each evolution is an automorphism
of the algebra of observables. Carried by the unitary matrix of an energy eigenbasis, it is the
evolution of the ensemble of energy eigenstates. The evolved observable is analytic in the complex
time, and an observable commuting with the Hamiltonian does not evolve.

## ii. Key results

* `Matrix.IsHermitian.heisenbergEvolution` is the evolution of observables at complex time.
* `Matrix.IsHermitian.heisenbergEvolution_add` is the group law of the evolution.
* `Matrix.IsHermitian.heisenbergEvolution_neg` says that reversing the sign of the Hamiltonian
  reverses the time.
* `Matrix.IsHermitian.heisenbergEvolution_of_commute` says that an observable commuting with the
  Hamiltonian is conserved.
* `Matrix.IsHermitian.differentiable_heisenbergEvolution` says that an evolved observable is
  analytic in the complex time.
* `Matrix.IsHermitian.heisenbergEvolution_hamiltonianMatrix` says that for a diagonal Hamiltonian
  it is the evolution of the ensemble.

## iii. Table of contents

- A. The evolution
- B. Group law and conserved quantities
- C. Analyticity in complex time
- D. Diagonal Hamiltonians

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the Heisenberg evolution of
  a finite system with Hamiltonian `H`, in units with `ℏ = 1`). [ref: birke_frohlich_kms]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open Constants Complex CanonicalEnsemble

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian)

/-! ## A. The evolution -/

/-- The Heisenberg-picture time evolution of observables at complex time `z`, for a Hermitian
Hamiltonian `H`. It sends an observable `A` to `e^{izH/ℏ} A e^{-izH/ℏ}`. -/
def heisenbergEvolution (_hH : H.IsHermitian) (z : ℂ) : Matrix ι ι ℂ ≃ₐ[ℂ] Matrix ι ι ℂ :=
  MulSemiringAction.toAlgEquiv ℂ _
    (ConjAct.toConjAct (Matrix.isUnit_exp ((I * z / ℏ) • H)).unit)

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Heisenberg evolution of a Hermitian Hamiltonian at complex time `z` conjugates an
observable `A` by exponentials of the Hamiltonian. -/
lemma heisenbergEvolution_apply (z : ℂ) (A : Matrix ι ι ℂ) :
    hH.heisenbergEvolution z A =
      NormedSpace.exp ((I * z / ℏ) • H) * A * NormedSpace.exp (-(I * z / ℏ) • H) := by
  simp [heisenbergEvolution, ConjAct.units_smul_def, Matrix.exp_neg]

/-- The Heisenberg evolution of a Hermitian Hamiltonian is the evolution of the ensemble of energy
eigenstates, with matrices in the energy eigenbasis written in the basis of the system. -/
lemma heisenbergEvolution_eq_eigenbasisStarAlgEquiv (z : ℂ) (A : Matrix ι ι ℂ) :
    hH.heisenbergEvolution z A = hH.eigenbasisStarAlgEquiv
      (hH.canonicalEnsemble.heisenbergEvolution z (hH.eigenbasisStarAlgEquiv.symm A)) := by
  rw [heisenbergEvolution_apply, eigenbasisStarAlgEquiv_apply, eigenbasisStarAlgEquiv_symm_apply,
    CanonicalEnsemble.heisenbergEvolution_eq_exp_mul_mul_exp, hH.exp_smul_eq, hH.exp_smul_eq]
  simp only [Matrix.mul_assoc]

/-! ## B. Group law and conserved quantities -/

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- An observable does not change under the Heisenberg evolution of a Hermitian Hamiltonian for
zero time. -/
@[simp] lemma heisenbergEvolution_zero (A : Matrix ι ι ℂ) : hH.heisenbergEvolution 0 A = A := by
  simp [heisenbergEvolution_apply]

/-- The Heisenberg evolution of an observable under a Hermitian Hamiltonian for the complex time
`z + w` is the evolution for `w` followed by the evolution for `z`. -/
lemma heisenbergEvolution_add (z w : ℂ) (A : Matrix ι ι ℂ) :
    hH.heisenbergEvolution (z + w) A = hH.heisenbergEvolution z (hH.heisenbergEvolution w A) := by
  simp only [heisenbergEvolution_eq_eigenbasisStarAlgEquiv, StarAlgEquiv.symm_apply_apply,
    hH.canonicalEnsemble.heisenbergEvolution_add]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Reversing the sign of a Hermitian Hamiltonian reverses the complex time of its Heisenberg
evolution. -/
lemma heisenbergEvolution_neg (z : ℂ) (A : Matrix ι ι ℂ) :
    hH.neg.heisenbergEvolution z A = hH.heisenbergEvolution (-z) A := by
  rw [hH.neg.heisenbergEvolution_apply, hH.heisenbergEvolution_apply]
  simp only [smul_neg, neg_smul, mul_neg, neg_div, neg_neg]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- An observable that commutes with a Hermitian Hamiltonian does not change under its Heisenberg
evolution at any complex time. -/
lemma heisenbergEvolution_of_commute {X : Matrix ι ι ℂ} (hX : Commute X H) (z : ℂ) :
    hH.heisenbergEvolution z X = X := by
  have hc : Commute X (NormedSpace.exp ((I * z / ℏ) • H)) := (hX.smul_right _).exp_right
  rw [heisenbergEvolution_apply, ← hc.eq, Matrix.mul_assoc,
    ← Matrix.exp_add_of_commute _ _ (((Commute.refl _).smul_left _).smul_right _), ← add_smul,
    add_neg_cancel, zero_smul, NormedSpace.exp_zero, Matrix.mul_one]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Hamiltonian of a finite quantum system is conserved by its Heisenberg evolution at every
complex time. -/
@[simp] lemma heisenbergEvolution_self (z : ℂ) : hH.heisenbergEvolution z H = H :=
  hH.heisenbergEvolution_of_commute (Commute.refl H) z

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- The Heisenberg evolution of a Hermitian Hamiltonian at complex time preserves the trace of an
observable. -/
lemma trace_heisenbergEvolution (z : ℂ) (A : Matrix ι ι ℂ) :
    (hH.heisenbergEvolution z A).trace = A.trace :=
  Matrix.trace_map (hH.heisenbergEvolution z) A

/-! ## C. Analyticity in complex time -/

open scoped Matrix.Norms.L2Operator in
/-- An observable evolved by a Hermitian Hamiltonian for the complex time `z` is an analytic
function of `z`, for the operator norm on matrices. -/
lemma differentiable_heisenbergEvolution (A : Matrix ι ι ℂ) :
    Differentiable ℂ fun z => hH.heisenbergEvolution z A := by
  simp only [heisenbergEvolution_eq_eigenbasisStarAlgEquiv, eigenbasisStarAlgEquiv_apply]
  exact ((hH.canonicalEnsemble.differentiable_heisenbergEvolution _).const_mul _).mul_const _

/-! ## D. Diagonal Hamiltonians -/

omit [MeasurableSingletonClass ι] in
/-- For the diagonal Hamiltonian matrix of an ensemble, the complex-time Heisenberg evolution of the
Hamiltonian is the Heisenberg evolution of the ensemble. -/
lemma heisenbergEvolution_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) (z : ℂ)
    (A : Matrix ι ι ℂ) :
    𝓒.hamiltonianMatrix_isHermitian.heisenbergEvolution z A = 𝓒.heisenbergEvolution z A := by
  rw [heisenbergEvolution_apply, CanonicalEnsemble.heisenbergEvolution_eq_exp_mul_mul_exp]

end Matrix.IsHermitian
