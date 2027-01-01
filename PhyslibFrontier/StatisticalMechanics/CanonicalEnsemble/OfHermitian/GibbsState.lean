/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.GibbsState
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.GibbsDensityMatrix

/-!
# The Gibbs state of a Hermitian Hamiltonian

## i. Overview

The Hamiltonian `H` of a finite quantum system, a Hermitian matrix, is diagonal in an eigenbasis.
The unitary matrix of this eigenbasis identifies the system with the ensemble of energy
eigenstates, where the Gibbs state is known. We define the Gibbs state of `H` by carrying the
Gibbs state of the ensemble back along this identification. Its expectation value of an observable
`A` is `Tr(ρ A)`, with `ρ` the Gibbs density matrix of `H`.

The Gibbs state is a KMS state of the Heisenberg dynamics of `H`, and the only one at its inverse
temperature. So the KMS condition characterizes thermal equilibrium of a finite system for every
Hermitian Hamiltonian, not only for a Hamiltonian that is diagonal in the chosen basis. For a
diagonal Hamiltonian this is the Gibbs state of the ensemble.

At a negative inverse temperature `-β`, the only KMS state of the dynamics of `H` is the Gibbs state
of the reversed Hamiltonian `-H` at `β`. Reversing the sign of the Hamiltonian runs the dynamics
backwards.

## ii. Key results

* `Matrix.IsHermitian.gibbsState` is the Gibbs state, with `Tr(ρ A)` as the expectation value of
  an observable `A` (`gibbsState_extend`).
* `Matrix.IsHermitian.isInvariant_gibbsState` says that the Gibbs state is stationary, and
  `Matrix.IsHermitian.gibbsState_extend_self` that the energy expectation value is the mean energy.
* `Matrix.IsHermitian.isKMSState_gibbsState` says that the Gibbs state satisfies the KMS condition.
* `Matrix.IsHermitian.isKMSState_iff_eq_gibbsState` says that it is the only KMS state at its
  inverse temperature.
* `Matrix.IsHermitian.isKMSState_neg_gibbsState` and
  `Matrix.IsHermitian.isKMSState_neg_iff_eq_gibbsState` are the same at a negative inverse
  temperature.

## iii. Table of contents

- A. The Gibbs state
- B. Equilibrium
- C. Diagonal Hamiltonians
- D. Negative inverse temperatures

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the KMS identity).
  [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Example 5.3.2](https://doi.org/10.1007/978-3-662-03444-6_3) (the Gibbs state
  of a finite system is its KMS state). [ref: bratteli_robinson_2]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Definition 5.3.1](https://doi.org/10.1007/978-3-662-03444-6_3) (the KMS
  condition at a real `β` of either sign). [ref: bratteli_robinson_2]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open ProbabilisticTheory Constants Complex CanonicalEnsemble
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {H : Matrix ι ι ℂ} (hH : H.IsHermitian) (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The Gibbs state -/

variable [Nonempty ι]

/-- The Gibbs state of the Hermitian Hamiltonian `H` at the temperature `T`, with Boltzmann
constant `kB`. It is the Gibbs state of the ensemble of energy eigenstates, carried to the system by
the unitary matrix of the eigenbasis. -/
def gibbsState : (ofCStarAlgebra (Matrix ι ι ℂ)).State :=
  (hH.canonicalEnsemble.gibbsState kB T).comap
    (Channel.ofStarAlgHom hH.eigenbasisStarAlgEquiv.symm.toStarAlgHom)

/-- The expectation value of an operator `A` in the Gibbs state of a Hermitian Hamiltonian is
`Tr(ρ A)`, with `ρ` the Gibbs density matrix of that Hamiltonian. -/
@[simp] lemma gibbsState_extend (A : Matrix ι ι ℂ) :
    (hH.gibbsState kB T).extend A = (hH.gibbsDensityMatrix kB T * A).trace := by
  rw [gibbsState, State.extend_comap]
  simp [Channel.extend_ofStarAlgHom_apply, eigenbasisStarAlgEquiv_symm_apply]
  rw [gibbsDensityMatrix_eq_mul_mul_star]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm (hH.eigenvectorUnitary : Matrix ι ι ℂ)]
  simp only [Matrix.mul_assoc]

/-- The expectation value of the Hamiltonian in the Gibbs state of a Hermitian Hamiltonian is the
mean energy of the ensemble of its energy eigenstates. -/
lemma gibbsState_extend_self :
    (hH.gibbsState kB T).extend H = (hH.canonicalEnsemble.meanEnergy kB T : ℂ) := by
  rw [gibbsState_extend, trace_gibbsDensityMatrix_mul_self]

/-- The Gibbs state of a Hermitian Hamiltonian is stationary under the Heisenberg dynamics of the
Hamiltonian. -/
lemma isInvariant_gibbsState :
    (hH.gibbsState kB T).IsInvariant hH.heisenbergDynamics.reversibleAction :=
  hH.heisenbergDynamics.isInvariant_reversibleAction_iff.mpr fun t A => by
    simp [hH.trace_gibbsDensityMatrix_mul_heisenbergDynamics kB T]

/-! ## B. Equilibrium -/

variable {ω : (ofCStarAlgebra (Matrix ι ι ℂ)).State}

/-- Carried back to the ensemble of energy eigenstates of a Hermitian Hamiltonian, the Gibbs state
of the Hamiltonian is the Gibbs state of that ensemble. -/
lemma gibbsState_comap_eigenbasisStarAlgEquiv :
    (hH.gibbsState kB T).comap (Channel.ofStarAlgHom hH.eigenbasisStarAlgEquiv.toStarAlgHom) =
      hH.canonicalEnsemble.gibbsState kB T :=
  Channel.ext fun A => congrArg (hH.canonicalEnsemble.gibbsState kB T)
    (Channel.leftInverse_ofStarAlgHom_symm hH.eigenbasisStarAlgEquiv A)

/-- The Gibbs state of a Hermitian Hamiltonian is a KMS state at the inverse temperature `β` of the
temperature, for the Heisenberg dynamics of the Hamiltonian. -/
lemma isKMSState_gibbsState :
    hH.heisenbergDynamics.IsKMSState (T.β kB) (hH.gibbsState kB T) := by
  refine (CStarDynamicalSystem.isKMSState_comap_iff hH.eigenbasisStarAlgEquiv
    hH.eigenbasisStarAlgEquiv_heisenbergDynamics).mp ?_
  rw [gibbsState_comap_eigenbasisStarAlgEquiv]
  exact hH.canonicalEnsemble.isKMSState_gibbsState kB T

/-- The Gibbs state of a Hermitian Hamiltonian is the only KMS state of the Heisenberg dynamics of
the Hamiltonian at the inverse temperature `β` of the temperature. -/
lemma isKMSState_iff_eq_gibbsState :
    hH.heisenbergDynamics.IsKMSState (T.β kB) ω ↔ ω = hH.gibbsState kB T := by
  refine ⟨fun h => ?_, fun h => h ▸ hH.isKMSState_gibbsState kB T⟩
  have hc := (hH.canonicalEnsemble.isKMSState_iff_eq_gibbsState kB T).mp
    ((CStarDynamicalSystem.isKMSState_comap_iff hH.eigenbasisStarAlgEquiv
      hH.eigenbasisStarAlgEquiv_heisenbergDynamics).mpr h)
  have hω : (ω.comap (Channel.ofStarAlgHom hH.eigenbasisStarAlgEquiv.toStarAlgHom)).comap
      (Channel.ofStarAlgHom hH.eigenbasisStarAlgEquiv.symm.toStarAlgHom) = ω :=
    Channel.ext fun B => congrArg ω
      (Channel.leftInverse_ofStarAlgHom_symm hH.eigenbasisStarAlgEquiv.symm B)
  rw [← hω, hc]
  rfl

/-- The Gibbs state of a Hermitian Hamiltonian is extremal among the equilibrium states at its
inverse temperature. -/
lemma isExtremeKMSState_gibbsState :
    hH.heisenbergDynamics.IsExtremeKMSState (T.β kB) (hH.gibbsState kB T) :=
  (hH.isKMSState_gibbsState kB T).isExtremeKMSState_of_unique
    fun _ => (hH.isKMSState_iff_eq_gibbsState kB T).mp

/-- The Gibbs state of a Hermitian Hamiltonian is a factor state. -/
lemma isFactor_gibbsState : (hH.gibbsState kB T).IsFactor :=
  (hH.isExtremeKMSState_gibbsState kB T).isFactor

/-! ## C. Diagonal Hamiltonians -/

/-- For the diagonal Hamiltonian matrix of an ensemble, the Gibbs state of the Hamiltonian is the
Gibbs state of the ensemble. -/
lemma gibbsState_hamiltonianMatrix (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒] :
    𝓒.hamiltonianMatrix_isHermitian.gibbsState kB T = 𝓒.gibbsState kB T := by
  have hext : (𝓒.hamiltonianMatrix_isHermitian.gibbsState kB T).extend =
      (𝓒.gibbsState kB T).extend := by
    ext A
    rw [gibbsState_extend, CanonicalEnsemble.gibbsState_extend,
      gibbsDensityMatrix_hamiltonianMatrix]
  exact (State.complexEquiv _).injective (Subtype.ext hext)

/-! ## D. Negative inverse temperatures -/

/-- The Gibbs state of a Hermitian Hamiltonian reversed in sign is a KMS state of the dynamics of
the original Hamiltonian at minus the inverse temperature. -/
lemma isKMSState_neg_gibbsState :
    hH.heisenbergDynamics.IsKMSState (-(T.β kB : ℝ)) (hH.neg.gibbsState kB T) := by
  have h := (hH.neg.isKMSState_gibbsState kB T).timeReversal
  rwa [heisenbergDynamics_neg, CStarDynamicalSystem.timeReversal_timeReversal] at h

/-- The Gibbs state of a Hermitian Hamiltonian reversed in sign is the only KMS state of the
dynamics of the original Hamiltonian at minus the inverse temperature. -/
lemma isKMSState_neg_iff_eq_gibbsState :
    hH.heisenbergDynamics.IsKMSState (-(T.β kB : ℝ)) ω ↔ ω = hH.neg.gibbsState kB T := by
  have h := hH.heisenbergDynamics.isKMSState_timeReversal_iff (β := -(T.β kB : ℝ)) (ω := ω)
  rw [neg_neg] at h
  rw [← h, ← heisenbergDynamics_neg]
  exact hH.neg.isKMSState_iff_eq_gibbsState kB T

end Matrix.IsHermitian
