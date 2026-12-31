/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.FactorState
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

Two independent systems at a common temperature form a combined ensemble. Its Gibbs state is the
product of the Gibbs states of the two systems. The two systems are uncorrelated, and each system
on its own is in its Gibbs state. Since the Gibbs state is the only KMS state, every KMS state of
the combined system at this temperature is this product state.

For finitely many independent copies, products of local operators determine the joint state.
Their Gibbs expectations and complex-time two-point correlations factorize over the copies.

## ii. Key results

* `CanonicalEnsemble.gibbsState` is the Gibbs state on the algebra of observables.
* `CanonicalEnsemble.gibbsState_extend` gives its expectation values `Tr(ρ A)`.
* `CanonicalEnsemble.isInvariant_gibbsState` says that the Gibbs state is stationary.
* `CanonicalEnsemble.isKMSState_gibbsState` says that the Gibbs state is a KMS state.
* `CanonicalEnsemble.isKMSState_iff_eq_gibbsState` says that the Gibbs state is the only KMS
  state at the inverse temperature of the ensemble.
* `CanonicalEnsemble.gibbsState_comap_of_commute` says that every symmetry of the dynamics leaves
  the Gibbs state unchanged.
* `CanonicalEnsemble.gibbsState_extend_kronecker` says that the Gibbs state of two independent
  systems is the product of their Gibbs states.
* `CanonicalEnsemble.extend_kronecker_of_isKMSState` says that every KMS state of two independent
  systems at the inverse temperature of the ensembles is this product state.
* `CanonicalEnsemble.isKMSState_nsmul_iff` characterizes equilibrium of independent copies
  by the Gibbs expectations of products of local operators.

## iii. Table of contents

- A. The Gibbs state
- B. The KMS condition
- C. Uniqueness of the KMS state
- D. Symmetries of the dynamics
- E. Two independent systems
- F. Independent copies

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
* Wikipedia contributors, Partition function (statistical mechanics), section "Partition
  functions of subsystems" (independent subsystems in the canonical ensemble).
  <https://en.wikipedia.org/wiki/Partition_function_(statistical_mechanics)#Partition_functions_of_subsystems>.
  [ref: wikipedia_partition_function]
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

/-- The finite Gibbs state is extremal among equilibrium states at its inverse temperature. -/
lemma isExtremeKMSState_gibbsState :
    𝓒.heisenbergDynamics.IsExtremeKMSState (T.β kB) (𝓒.gibbsState kB T) :=
  (𝓒.isKMSState_gibbsState kB T).isExtremeKMSState_of_unique
    fun _ => (𝓒.isKMSState_iff_eq_gibbsState kB T).mp

/-- The Gibbs state of a finite canonical ensemble is a factor state. -/
lemma isFactor_gibbsState : (𝓒.gibbsState kB T).IsFactor :=
  (𝓒.isExtremeKMSState_gibbsState kB T).isFactor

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

/-! ## E. Two independent systems -/

open scoped Kronecker

variable {ι1 : Type} [Fintype ι1] [DecidableEq ι1] [Nonempty ι1] [MeasurableSpace ι1]
  [MeasurableSingletonClass ι1] (𝓒1 : CanonicalEnsemble ι1) [IsFinite 𝓒1]

/-- In the Gibbs state of two independent systems at a common temperature, the expectation value
of `A ⊗ₖ B`, for an operator `A` of the first system and `B` of the second, is the product of
their expectation values in the Gibbs states of the two systems. -/
lemma gibbsState_extend_kronecker (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ) :
    ((𝓒 + 𝓒1).gibbsState kB T).extend (A ⊗ₖ B) =
      (𝓒.gibbsState kB T).extend A * (𝓒1.gibbsState kB T).extend B := by
  simp [trace_gibbsDensityMatrix_mul_kronecker]

/-- In the Gibbs state of two independent systems, the expectation value of `A ⊗ₖ 1`, an operator
`A` of the first system acting on the combined system, is that of `A` in the Gibbs state of the
first system. -/
lemma gibbsState_extend_kronecker_one (A : Matrix ι ι ℂ) :
    ((𝓒 + 𝓒1).gibbsState kB T).extend (A ⊗ₖ (1 : Matrix ι1 ι1 ℂ)) =
      (𝓒.gibbsState kB T).extend A := by
  rw [gibbsState_extend_kronecker, gibbsState_extend 𝓒1, Matrix.mul_one, trace_gibbsDensityMatrix,
    mul_one]

/-- In the Gibbs state of two independent systems, the expectation value of `1 ⊗ₖ B`, an operator
`B` of the second system acting on the combined system, is that of `B` in the Gibbs state of the
second system. -/
lemma gibbsState_extend_one_kronecker (B : Matrix ι1 ι1 ℂ) :
    ((𝓒 + 𝓒1).gibbsState kB T).extend ((1 : Matrix ι ι ℂ) ⊗ₖ B) =
      (𝓒1.gibbsState kB T).extend B := by
  rw [gibbsState_extend_kronecker, gibbsState_extend 𝓒, Matrix.mul_one, trace_gibbsDensityMatrix,
    one_mul]

/-- In every KMS state `ω` of two independent systems at the inverse temperature of the ensembles,
the expectation value of `A ⊗ₖ B`, for an operator `A` of the first system and `B` of the second,
is the product of the Gibbs expectation values of `A` and `B`. -/
lemma extend_kronecker_of_isKMSState
    {ω : (ofCStarAlgebra (Matrix (ι × ι1) (ι × ι1) ℂ)).State}
    (h : (𝓒 + 𝓒1).heisenbergDynamics.IsKMSState (T.β kB) ω)
    (A : Matrix ι ι ℂ) (B : Matrix ι1 ι1 ℂ) :
    ω.extend (A ⊗ₖ B) = (𝓒.gibbsState kB T).extend A * (𝓒1.gibbsState kB T).extend B := by
  rw [((𝓒 + 𝓒1).isKMSState_iff_eq_gibbsState kB T).mp h, gibbsState_extend_kronecker]

/-- The first marginal of the Gibbs state of two independent systems is the Gibbs state of
the first system at the same temperature. -/
lemma gibbsState_comap_kroneckerOneStarAlgHom :
    ((𝓒 + 𝓒1).gibbsState kB T).comap
      (Channel.ofStarAlgHom (Matrix.kroneckerOneStarAlgHom ι1)) = 𝓒.gibbsState kB T :=
  (𝓒.isKMSState_iff_eq_gibbsState kB T).mp
    (𝓒.isKMSState_comap_kroneckerOneStarAlgHom 𝓒1 ((𝓒 + 𝓒1).isKMSState_gibbsState kB T))

/-- The second marginal of the Gibbs state of two independent systems is the Gibbs state of
the second system at the same temperature. -/
lemma gibbsState_comap_oneKroneckerStarAlgHom :
    ((𝓒 + 𝓒1).gibbsState kB T).comap
      (Channel.ofStarAlgHom (Matrix.oneKroneckerStarAlgHom ι)) = 𝓒1.gibbsState kB T :=
  (𝓒1.isKMSState_iff_eq_gibbsState kB T).mp
    (𝓒.isKMSState_comap_oneKroneckerStarAlgHom 𝓒1 ((𝓒 + 𝓒1).isKMSState_gibbsState kB T))

/-! ## F. Independent copies -/

open Matrix

variable {n : ℕ} {ρ : (ofCStarAlgebra (Matrix (Fin n → ι) (Fin n → ι) ℂ)).State}

/-- The Gibbs state of independent copies is the product of their Gibbs states. -/
lemma gibbsState_extend_kroneckerPi (A : Fin n → Matrix ι ι ℂ) :
    ((nsmul n 𝓒).gibbsState kB T).extend (kroneckerPi A) =
      ∏ k, (𝓒.gibbsState kB T).extend (A k) := by
  simp only [gibbsState_extend, trace_gibbsDensityMatrix_mul_kroneckerPi]

/-- Each copy in a joint Gibbs state of independent copies is in its own Gibbs state. -/
lemma gibbsState_comap_kroneckerPiStarAlgHom (k : Fin n) :
    ((nsmul n 𝓒).gibbsState kB T).comap (Channel.ofStarAlgHom (kroneckerPiStarAlgHom k)) =
      𝓒.gibbsState kB T :=
  (𝓒.isKMSState_iff_eq_gibbsState kB T).mp
    (𝓒.isKMSState_comap_kroneckerPiStarAlgHom ((nsmul n 𝓒).isKMSState_gibbsState kB T) k)

/-- At the ensemble's inverse temperature every KMS state of independent copies gives
factorized Gibbs expectation values for products of local operators. -/
lemma extend_kroneckerPi_of_isKMSState
    (h : (nsmul n 𝓒).heisenbergDynamics.IsKMSState (T.β kB) ρ)
    (A : Fin n → Matrix ι ι ℂ) :
    ρ.extend (kroneckerPi A) = ∏ k, (𝓒.gibbsState kB T).extend (A k) := by
  rw [((nsmul n 𝓒).isKMSState_iff_eq_gibbsState kB T).mp h, gibbsState_extend_kroneckerPi]

/-- The complex-time two-point correlation of product operators in a KMS state at the
ensemble's inverse temperature factorizes over independent copies. -/
lemma extend_mul_heisenbergEvolution_kroneckerPi_of_isKMSState
    (h : (nsmul n 𝓒).heisenbergDynamics.IsKMSState (T.β kB) ρ)
    (z : ℂ) (A B : Fin n → Matrix ι ι ℂ) :
    ρ.extend (kroneckerPi A * (nsmul n 𝓒).heisenbergEvolution z (kroneckerPi B)) =
      ∏ k, (𝓒.gibbsState kB T).extend (A k * 𝓒.heisenbergEvolution z (B k)) := by
  rw [heisenbergEvolution_kroneckerPi, ← kroneckerPi_mul,
    𝓒.extend_kroneckerPi_of_isKMSState kB T h]

/-- A state of independent copies is KMS at the ensemble's inverse temperature exactly
when all products of local operators have factorized Gibbs expectation values. -/
lemma isKMSState_nsmul_iff :
    (nsmul n 𝓒).heisenbergDynamics.IsKMSState (T.β kB) ρ ↔
      ∀ A : Fin n → Matrix ι ι ℂ,
        ρ.extend (kroneckerPi A) = ∏ k, (𝓒.gibbsState kB T).extend (A k) := by
  refine ⟨𝓒.extend_kroneckerPi_of_isKMSState kB T, fun h => ?_⟩
  apply ((nsmul n 𝓒).isKMSState_iff_eq_gibbsState kB T).mpr
  have hext : ρ.extend = ((nsmul n 𝓒).gibbsState kB T).extend := by
    ext A
    rw [matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one (A i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul, map_smul,
      ← kroneckerPi_single, h, gibbsState_extend_kroneckerPi]
  exact (State.complexEquiv _).injective (Subtype.ext hext)

end CanonicalEnsemble
