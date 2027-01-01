/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.OfHermitian.GibbsState

/-!
# KMS states of a Hermitian Hamiltonian

## i. Overview

A Kubo–Martin–Schwinger (KMS) state is a thermal equilibrium state, characterized through the time
evolution and the expectation values. Here the time evolution is the Heisenberg dynamics of a
finite quantum system whose Hamiltonian `H` is a Hermitian matrix.

At every real inverse temperature `β`, positive or negative, there is exactly one KMS state. Its
expectation value of an observable `A` is `Tr(ρ A)`, with `ρ` the Gibbs density matrix of `H` at
`β`. For `β ≥ 0` it is the Gibbs state of `H` at `β`. For `β < 0` it is the Gibbs state of the
reversed Hamiltonian `-H` at `-β`. Every such state is extremal and a factor state. At a negative
inverse temperature the states of higher energy are the more populated.

## ii. Key results

* `Matrix.IsHermitian.isKMSState_iff_extend_eq` says that a state is a KMS state at a real inverse
  temperature exactly when its expectation values are given by the Gibbs density matrix.
* `Matrix.IsHermitian.existsUnique_isKMSState` says that there is exactly one KMS state at each real
  inverse temperature.
* `Matrix.IsHermitian.isExtremeKMSState_of_isKMSState` and
  `Matrix.IsHermitian.isFactor_of_isKMSState` say that every such state is extremal and a factor
  state.
* `Matrix.IsHermitian.extend_eigenbasisStarAlgEquiv_single_le_of_isKMSState` says that at a
  negative inverse temperature the higher energy levels are the more populated.

## iii. Table of contents

- A. Existence and uniqueness
- B. Extremal and factor states
- C. Population inversion

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., Section 2.1,
  [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the KMS identity).
  [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Definition 5.3.1](https://doi.org/10.1007/978-3-662-03444-6_3) (the KMS
  condition at a real `β` of either sign). [ref: bratteli_robinson_2]
* Wikipedia contributors, Negative temperature, section "Nuclear spins" (spin systems with negative
  absolute temperature). <https://en.wikipedia.org/wiki/Negative_temperature#Nuclear_spins>.
  [ref: wikipedia_negative_temperature]
-/

@[expose] public noncomputable section

namespace Matrix.IsHermitian

open ProbabilisticTheory Constants Complex CanonicalEnsemble
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [MeasurableSingletonClass ι]
  [Nonempty ι] {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
  {ω : (ofCStarAlgebra (Matrix ι ι ℂ)).State}

/-! ## A. Existence and uniqueness -/

/-- At every real inverse temperature the Heisenberg dynamics of a Hermitian Hamiltonian has a KMS
state whose expectation values are given by the Gibbs density matrix at that inverse temperature. -/
lemma exists_isKMSState_extend_eq (β : ℝ) :
    ∃ ω : (ofCStarAlgebra (Matrix ι ι ℂ)).State, hH.heisenbergDynamics.IsKMSState β ω ∧
      ∀ A, ω.extend A = (hH.gibbsDensityMatrixAt β * A).trace := by
  obtain ⟨kB, T, ⟨-, hT, h⟩ | ⟨-, hT, h⟩⟩ := hH.exists_gibbsDensityMatrixAt_eq β
  · refine ⟨hH.gibbsState kB T, ?_, fun A => by rw [gibbsState_extend, h]⟩
    simpa [hT] using hH.isKMSState_gibbsState kB T
  · refine ⟨hH.neg.gibbsState kB T, ?_, fun A => by rw [gibbsState_extend, h]⟩
    simpa [hT] using hH.isKMSState_neg_gibbsState kB T

/-- A KMS state of the Heisenberg dynamics of a Hermitian Hamiltonian is unique at every real
inverse temperature. -/
lemma eq_of_isKMSState {β : ℝ} {ω' : (ofCStarAlgebra (Matrix ι ι ℂ)).State}
    (h : hH.heisenbergDynamics.IsKMSState β ω) (h' : hH.heisenbergDynamics.IsKMSState β ω') :
    ω = ω' := by
  obtain ⟨kB, T, ⟨-, hT, -⟩ | ⟨-, hT, -⟩⟩ := hH.exists_gibbsDensityMatrixAt_eq β
  · rw [← hT, hH.isKMSState_iff_eq_gibbsState] at h h'
    rw [h, h']
  · rw [← neg_eq_iff_eq_neg.mpr hT, hH.isKMSState_neg_iff_eq_gibbsState] at h h'
    rw [h, h']

/-- A state is a KMS state of the Heisenberg dynamics of a Hermitian Hamiltonian at a real inverse
temperature exactly when its expectation values are given by the Gibbs density matrix at that
inverse temperature. -/
lemma isKMSState_iff_extend_eq (β : ℝ) :
    hH.heisenbergDynamics.IsKMSState β ω ↔
      ∀ A, ω.extend A = (hH.gibbsDensityMatrixAt β * A).trace := by
  obtain ⟨ω₀, h₀, e₀⟩ := hH.exists_isKMSState_extend_eq β
  refine ⟨fun h A => ?_, fun h => ?_⟩
  · rw [hH.eq_of_isKMSState h h₀, e₀]
  · have hext : ω.extend = ω₀.extend := by
      ext A
      exact (h A).trans (e₀ A).symm
    exact (State.complexEquiv _).injective (Subtype.ext hext) ▸ h₀

/-- A finite quantum system with a Hermitian Hamiltonian has exactly one KMS state at each real
inverse temperature, positive or negative. -/
lemma existsUnique_isKMSState (β : ℝ) :
    ∃! ω : (ofCStarAlgebra (Matrix ι ι ℂ)).State, hH.heisenbergDynamics.IsKMSState β ω := by
  obtain ⟨ω₀, h₀, -⟩ := hH.exists_isKMSState_extend_eq β
  exact ⟨ω₀, h₀, fun _ h => hH.eq_of_isKMSState h h₀⟩

/-! ## B. Extremal and factor states -/

/-- A KMS state of the Heisenberg dynamics of a Hermitian Hamiltonian at any real inverse
temperature is extremal among the equilibrium states at that inverse temperature. -/
lemma isExtremeKMSState_of_isKMSState {β : ℝ} (h : hH.heisenbergDynamics.IsKMSState β ω) :
    hH.heisenbergDynamics.IsExtremeKMSState β ω :=
  h.isExtremeKMSState_of_unique fun _ h' => hH.eq_of_isKMSState h' h

/-- A KMS state of the Heisenberg dynamics of a Hermitian Hamiltonian at any real inverse
temperature is a factor state. -/
lemma isFactor_of_isKMSState {β : ℝ} (h : hH.heisenbergDynamics.IsKMSState β ω) : ω.IsFactor :=
  (hH.isExtremeKMSState_of_isKMSState h).isFactor

/-! ## C. Population inversion -/

omit [Nonempty ι] in
/-- In a KMS state of the dynamics of a Hermitian Hamiltonian at a negative inverse temperature,
the occupation of an energy eigenstate does not decrease when the energy increases. -/
lemma extend_eigenbasisStarAlgEquiv_single_le_of_isKMSState {β : ℝ} (hβ : β < 0)
    (h : hH.heisenbergDynamics.IsKMSState β ω) {i j : ι}
    (hij : hH.eigenvalues i ≤ hH.eigenvalues j) :
    ω.extend (hH.eigenbasisStarAlgEquiv (Matrix.single i i 1)) ≤
      ω.extend (hH.eigenbasisStarAlgEquiv (Matrix.single j j 1)) := by
  have h' := (CStarDynamicalSystem.isKMSState_comap_iff hH.eigenbasisStarAlgEquiv
    hH.eigenbasisStarAlgEquiv_heisenbergDynamics).mpr h
  have key := hH.canonicalEnsemble.extend_single_self_eq_of_isKMSState h' i j
  simp [State.extend_comap, Channel.extend_ofStarAlgHom_apply] at key
  have hpos : 0 ≤ ω.extend (hH.eigenbasisStarAlgEquiv (Matrix.single j j 1)) := by
    refine map_nonneg ω.extend ?_
    have := star_mul_self_nonneg (hH.eigenbasisStarAlgEquiv (Matrix.single j j 1))
    rwa [← map_star, ← map_mul, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single,
      star_one, Matrix.single_mul_single_same, mul_one] at this
  have hc : cexp (-(β * (hH.eigenvalues i - hH.eigenvalues j))) =
      ((Real.exp (-(β * (hH.eigenvalues i - hH.eigenvalues j))) : ℝ) : ℂ) := by
    push_cast
    rfl
  have hle : Real.exp (-(β * (hH.eigenvalues i - hH.eigenvalues j))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  rw [key, hc]
  calc ((Real.exp (-(β * (hH.eigenvalues i - hH.eigenvalues j))) : ℝ) : ℂ) *
        ω.extend (hH.eigenbasisStarAlgEquiv (Matrix.single j j 1))
      ≤ 1 * ω.extend (hH.eigenbasisStarAlgEquiv (Matrix.single j j 1)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hle) hpos
    _ = _ := one_mul _

end Matrix.IsHermitian
