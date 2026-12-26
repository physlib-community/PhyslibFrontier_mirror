/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.KMSState

/-!
# The Gibbs state of a finite canonical ensemble

## i. Overview

The Gibbs density matrix `ρ` of a canonical ensemble with finitely many microstates gives a
state on the algebra of observables. Its expectation value of an operator `A` is `Tr(ρ A)`. This
state is stationary, because the Hamiltonian commutes with `ρ`.

The Gibbs state is a Kubo–Martin–Schwinger (KMS) state at the inverse temperature `β` of the
ensemble, for the Heisenberg dynamics of the ensemble. Take two operators `A` and `B`. Let
`heisenbergEvolution z B` be the operator `B` evolved for the complex time `z`. Then the thermal
correlation `F(z) = Tr(ρ A (heisenbergEvolution z B))` is defined at every complex time. It is
analytic, because the matrix elements of `heisenbergEvolution z B` are. It is bounded on the strip
`0 ≤ Im z ≤ ℏβ`, because these matrix elements grow at most exponentially with `Im z`. On the
upper edge of the strip the KMS identity `kms_condition` of the Gibbs density matrix gives the
correlation in the opposite order. So the Gibbs state satisfies the KMS condition.

Conversely, the Gibbs state is the only KMS state at this inverse temperature, because the
Heisenberg dynamics of a finite ensemble has at most one KMS state at each inverse temperature.

A symmetry of the dynamics maps KMS states to KMS states. Since the Gibbs state is the only one,
every symmetry of the dynamics leaves the Gibbs state unchanged.

## ii. Key results

* `CanonicalEnsemble.gibbsState` is the Gibbs state on the algebra of observables.
* `CanonicalEnsemble.gibbsState_extend` gives its expectation values `Tr(ρ A)`.
* `CanonicalEnsemble.isInvariant_gibbsState` says that the Gibbs state is stationary.
* `CanonicalEnsemble.isKMSState_gibbsState` says that the Gibbs state is a KMS state.
* `CanonicalEnsemble.isKMSState_iff_eq_gibbsState` says that the Gibbs state is the only KMS
  state at the inverse temperature of the ensemble.
* `CanonicalEnsemble.gibbsState_comap_of_commute` says that every symmetry of the dynamics leaves
  the Gibbs state unchanged.

## iii. Table of contents

- A. The Gibbs state
- B. The KMS condition
- C. Uniqueness of the KMS state
- D. Symmetries of the dynamics

## iv. References

* Wikipedia contributors, KMS state, introduction, which credits the condition to Kubo (1957) and
  Martin and Schwinger (1959).
  <https://en.wikipedia.org/wiki/KMS_state>. [ref: wikipedia_kms_state]
* R. Kubo, Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and Simple
  Applications to Magnetic and Conduction Problems, J. Phys. Soc. Jpn. 12 (1957), pp. 570–586,
  abstract (the quantum-mechanical correlation functions of a system and the relations between
  them). <https://doi.org/10.1143/JPSJ.12.570>. [ref: kubo_1957]
* P. C. Martin and J. Schwinger, Theory of Many-Particle Systems. I, Phys. Rev. 115 (1959),
  pp. 1342–1373, third section (time-dependent Green's functions) and fifth section (their boundary
  conditions), as numbered in the abstract. <https://doi.org/10.1103/PhysRev.115.1342>.
  [ref: martin_schwinger_1959]
* L. Birke and J. Fröhlich, KMS, etc., Section 1 (the KMS condition as a characterisation of
  thermal equilibrium, credited to Kubo and to Martin and Schwinger).
  <https://ar5iv.labs.arxiv.org/html/math-ph/0204023#S1>. [ref: birke_frohlich_kms]
* L. Birke and J. Fröhlich, KMS, etc., §2.1,
  [equation (2.1)](https://arxiv.org/html/math-ph/0204023v1#S2.E1) (the Gibbs density matrix),
  [equation (2.2)](https://arxiv.org/html/math-ph/0204023v1#S2.E2) (its expectation values),
  [equation (2.3)](https://arxiv.org/html/math-ph/0204023v1#S2.E3) (the time evolution) and
  [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the KMS identity, there
  called the condition characterizing equilibrium states). [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Example 5.3.2](https://doi.org/10.1007/978-3-662-03444-6_3).
  [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CanonicalEnsemble

open ProbabilisticTheory Constants Complex
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [MeasurableSpace ι]
  [MeasurableSingletonClass ι] (𝓒 : CanonicalEnsemble ι) [IsFinite 𝓒]
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The Gibbs state -/

/-- The Gibbs state of the ensemble at temperature `T`, with Boltzmann constant `kB`. Its
expectation value of an operator `A` is `Tr(ρ A)`, with `ρ` the Gibbs density matrix. -/
noncomputable def gibbsState : (ofCStarAlgebra (Matrix ι ι ℂ)).State :=
  (State.complexEquiv (Matrix ι ι ℂ)).symm
    ⟨.mk₀ ((Matrix.traceLinearMap ι ℂ ℂ).comp (LinearMap.mulLeft ℂ (𝓒.gibbsDensityMatrix kB T)))
      fun A hA => by
        rw [LinearMap.comp_apply, Matrix.traceLinearMap_apply, LinearMap.mulLeft_apply,
          trace_gibbsDensityMatrix_mul]
        exact Finset.sum_nonneg fun i _ => mul_nonneg
          (zero_le_real.mpr (𝓒.probability_nonneg_finite kB T i))
          (Matrix.nonneg_iff_posSemidef.mp hA).diag_nonneg,
    (congrArg Matrix.trace (Matrix.mul_one _)).trans (𝓒.trace_gibbsDensityMatrix kB T)⟩

/-- The expectation value of an operator `A` in the Gibbs state is `Tr(ρ A)`, with `ρ` the Gibbs
density matrix. -/
@[simp] lemma gibbsState_extend (A : Matrix ι ι ℂ) :
    (𝓒.gibbsState kB T).extend A = (𝓒.gibbsDensityMatrix kB T * A).trace :=
  congrArg (fun f => f.1 A) ((State.complexEquiv (Matrix ι ι ℂ)).apply_symm_apply _)

/-- The Gibbs state is stationary under the Heisenberg dynamics of the ensemble. -/
lemma isInvariant_gibbsState :
    (𝓒.gibbsState kB T).IsInvariant 𝓒.heisenbergDynamics.reversibleAction :=
  𝓒.heisenbergDynamics.isInvariant_reversibleAction_iff.mpr fun t A => by
    simp [trace_gibbsDensityMatrix_mul_heisenbergEvolution]

/-! ## B. The KMS condition -/

/-- The Gibbs state is a KMS state at the inverse temperature `β` of the ensemble, for its
Heisenberg dynamics. This is Example 5.3.2 of Bratteli and Robinson, Volume 2. -/
lemma isKMSState_gibbsState :
    𝓒.heisenbergDynamics.IsKMSState (T.β kB) (𝓒.gibbsState kB T) := by
  intro A B
  let φ := (Matrix.traceLinearMap ι ℂ ℂ).comp
    (LinearMap.mulLeft ℂ (𝓒.gibbsDensityMatrix kB T * A))
  have hd := 𝓒.differentiable_apply_heisenbergEvolution φ B
  exact ⟨fun z => φ (𝓒.heisenbergEvolution z B), hd.differentiableOn, hd.continuous.continuousOn,
    𝓒.isBounded_apply_heisenbergEvolution φ B _, fun t => by simp [φ],
    fun t => by simp [φ, mul_assoc, kms_condition]⟩

/-! ## C. Uniqueness of the KMS state -/

variable {ω : (ofCStarAlgebra (Matrix ι ι ℂ)).State}

/-- The Gibbs state is the only KMS state of the Heisenberg dynamics at the inverse temperature
`β` of the ensemble. So for a finite system the KMS condition characterizes the Gibbs state. -/
lemma isKMSState_iff_eq_gibbsState :
    𝓒.heisenbergDynamics.IsKMSState (T.β kB) ω ↔ ω = 𝓒.gibbsState kB T :=
  ⟨fun h => 𝓒.eq_of_isKMSState h (𝓒.isKMSState_gibbsState kB T),
    fun h => h ▸ 𝓒.isKMSState_gibbsState kB T⟩

/-! ## D. Symmetries of the dynamics -/

variable {E : Matrix ι ι ℂ ≃⋆ₐ[ℂ] Matrix ι ι ℂ}

/-- The Gibbs state is unchanged by every symmetry of the dynamics, that is by every
⋆-automorphism `E` of the operators that commutes with the Heisenberg dynamics. -/
lemma gibbsState_comap_of_commute
    (hE : ∀ t A, E (𝓒.heisenbergDynamics t A) = 𝓒.heisenbergDynamics t (E A)) :
    (𝓒.gibbsState kB T).comap (Channel.ofStarAlgHom E.toStarAlgHom) = 𝓒.gibbsState kB T :=
  (𝓒.isKMSState_iff_eq_gibbsState kB T).mp
    ((CStarDynamicalSystem.isKMSState_comap_iff_of_commute hE).mpr (𝓒.isKMSState_gibbsState kB T))

/-- An operator `A` and its image `E A` under a symmetry of the dynamics have the same thermal
expectation value `Tr(ρ A)`, with `ρ` the Gibbs density matrix. -/
lemma trace_gibbsDensityMatrix_mul_of_commute
    (hE : ∀ t A, E (𝓒.heisenbergDynamics t A) = 𝓒.heisenbergDynamics t (E A)) (A : Matrix ι ι ℂ) :
    (𝓒.gibbsDensityMatrix kB T * E A).trace = (𝓒.gibbsDensityMatrix kB T * A).trace := by
  simpa [State.extend_comap, Channel.extend_ofStarAlgHom_apply] using
    DFunLike.congr_fun (congrArg State.extend (𝓒.gibbsState_comap_of_commute kB T hE)) A

end CanonicalEnsemble
