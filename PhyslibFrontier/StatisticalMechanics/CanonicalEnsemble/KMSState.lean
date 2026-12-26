/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Matrix.Order
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.KMSState
public import PhyslibFrontier.StatisticalMechanics.CanonicalEnsemble.HeisenbergDynamics

/-!
# KMS states of a finite canonical ensemble

## i. Overview

A Kubo–Martin–Schwinger (KMS) state is a thermal equilibrium state, characterized only through
the time evolution and the expectation values. Kubo (1957) and Martin and Schwinger (1959) found
the condition. Haag, Hugenholtz and Winnink (1967) proposed it as the definition of thermal
equilibrium. This file shows that the Heisenberg dynamics of an
ensemble with finitely many microstates has at most one KMS state at each inverse temperature `β`.

Every observable `B` is entire analytic for the Heisenberg dynamics. Its evolution extends to
every complex time `z` as `heisenbergEvolution z B`. So in a KMS state the general KMS identity on
entire analytic operators gives `ω(B A) = ω(A (heisenbergEvolution (iℏβ) B))`. Conversely, a state
with this identity for all observables is a KMS state. This is the KMS identity (2.4) of Birke and
Fröhlich, which characterizes the equilibrium states of a finite system.

Apply this to the transition operators `|i⟩⟨j|` between energy eigenstates. The off-diagonal ones
have expectation value zero. The occupations of two energy eigenstates have the ratio
`e^{-β(E_i - E_j)}`, the ratio of their Boltzmann factors. The occupations add up to one, so they
are fixed, and with them the state.

## ii. Key results

* `CanonicalEnsemble.extend_mul_eq_extend_mul_heisenbergEvolution` says that in a KMS state,
  moving an observable from the left to the right of another evolves it for the time `iℏβ`.
* `CanonicalEnsemble.isKMSState_iff_extend_mul_eq_extend_mul_heisenbergEvolution` says that this
  identity characterizes the KMS states.
* `CanonicalEnsemble.extend_single_self_eq_of_isKMSState` says that in a KMS state the
  occupations of the energy eigenstates have the ratios of their Boltzmann factors.
* `CanonicalEnsemble.eq_of_isKMSState` says that there is at most one KMS state at each inverse
  temperature.

## iii. Table of contents

- A. The KMS identity at imaginary time
- B. Uniqueness of the KMS state

## iv. References

* R. Kubo, Statistical-Mechanical Theory of Irreversible Processes. I. General Theory and Simple
  Applications to Magnetic and Conduction Problems, J. Phys. Soc. Jpn. 12 (1957), pp. 570–586,
  abstract (the quantum-mechanical correlation functions of a system and the relations between
  them). <https://doi.org/10.1143/JPSJ.12.570>. [ref: kubo_1957]
* P. C. Martin and J. Schwinger, Theory of Many-Particle Systems. I, Phys. Rev. 115 (1959),
  pp. 1342–1373, third section (time-dependent Green's functions) and fifth section (their boundary
  conditions), as numbered in the abstract. <https://doi.org/10.1103/PhysRev.115.1342>.
  [ref: martin_schwinger_1959]
* R. Haag, N. M. Hugenholtz and M. Winnink, On the equilibrium states in quantum statistical
  mechanics, Commun. Math. Phys. 5 (1967), pp. 215–236, abstract (the Kubo–Martin–Schwinger
  boundary condition for thermal equilibrium).
  <https://projecteuclid.org/euclid.cmp/1103840050>. [ref: haag_hugenholtz_winnink_1967]
* L. Birke and J. Fröhlich, KMS, etc., §2.1,
  [equation (2.4)](https://arxiv.org/html/math-ph/0204023v1#S2.E4) (the KMS identity, there
  called the condition characterizing equilibrium states). [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Def. 5.3.1](https://doi.org/10.1007/978-3-662-03444-6_3) (the KMS condition
  on analytic elements). [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CanonicalEnsemble

open ProbabilisticTheory Constants Complex
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] (𝓒 : CanonicalEnsemble ι)
  {β : ℝ} {ω ω' : (ofCStarAlgebra (Matrix ι ι ℂ)).State}

/-! ## A. The KMS identity at imaginary time -/

/-- In a KMS state at inverse temperature `β` of the Heisenberg dynamics, moving the observable `B`
from the left to the right of the observable `A` evolves `B` for the imaginary time `iℏβ`. -/
lemma extend_mul_eq_extend_mul_heisenbergEvolution (h : 𝓒.heisenbergDynamics.IsKMSState β ω)
    (A B : Matrix ι ι ℂ) :
    ω.extend (B * A) = ω.extend (A * 𝓒.heisenbergEvolution (I * ℏ * β) B) :=
  (h.extend_mul_apply A (𝓒.differentiable_heisenbergEvolution B) fun _ => rfl).symm

/-- A state `ω` is a KMS state at inverse temperature `β` of the Heisenberg dynamics exactly when
moving any observable `B` from the left to the right of any observable `A` evolves `B` for the
imaginary time `iℏβ`. -/
lemma isKMSState_iff_extend_mul_eq_extend_mul_heisenbergEvolution :
    𝓒.heisenbergDynamics.IsKMSState β ω ↔
      ∀ A B, ω.extend (B * A) = ω.extend (A * 𝓒.heisenbergEvolution (I * ℏ * β) B) := by
  rw [CStarDynamicalSystem.isKMSState_iff_of_forall_isEntireAnalytic
    𝓒.isEntireAnalytic_heisenbergDynamics]
  refine ⟨fun h A B => (h A B _ (𝓒.differentiable_heisenbergEvolution B) fun _ => rfl).symm,
    fun h A B f hf hfB => ?_⟩
  rw [CStarDynamicalSystem.eq_of_differentiable hf hfB (𝓒.differentiable_heisenbergEvolution B)
    fun _ => rfl]
  exact (h A B).symm

/-! ## B. Uniqueness of the KMS state -/

/-- In a KMS state of the Heisenberg dynamics, the transition operator `|i⟩⟨j|` between the energy
eigenstates of two different microstates `i` and `j` has expectation value zero. -/
lemma extend_single_eq_zero_of_isKMSState (h : 𝓒.heisenbergDynamics.IsKMSState β ω) {i j : ι}
    (hij : i ≠ j) : ω.extend (Matrix.single i j 1) = 0 := by
  simpa [heisenbergEvolution_single, hij.symm] using
    𝓒.extend_mul_eq_extend_mul_heisenbergEvolution h (Matrix.single i j 1) (Matrix.single i i 1)

/-- In a KMS state at inverse temperature `β` of the Heisenberg dynamics, the occupation of the
energy eigenstate of the microstate `i` is `e^{-β(E_i - E_j)}` times that of the microstate `j`,
where `E_i` and `E_j` are the energies of these microstates. -/
lemma extend_single_self_eq_of_isKMSState (h : 𝓒.heisenbergDynamics.IsKMSState β ω) (i j : ι) :
    ω.extend (Matrix.single i i 1) =
      exp (-(β * (𝓒.energy i - 𝓒.energy j))) * ω.extend (Matrix.single j j 1) := by
  have hexp : I * (I * ℏ * β) * (𝓒.energy i - 𝓒.energy j) / ℏ =
      -(β * (𝓒.energy i - 𝓒.energy j)) := by
    field_simp [ℏ_ofReal_ne_zero]
    simp
  have h' := 𝓒.extend_mul_eq_extend_mul_heisenbergEvolution h (Matrix.single j i 1)
    (Matrix.single i j 1)
  rwa [Matrix.single_mul_single_same, heisenbergEvolution_single, Matrix.single_mul_single_same,
    hexp, mul_one, one_mul, ← smul_eq_mul, ← Matrix.smul_single, map_smul, smul_eq_mul] at h'

/-- The Heisenberg dynamics of a finite ensemble has at most one KMS state at each inverse
temperature `β`. -/
lemma eq_of_isKMSState (h : 𝓒.heisenbergDynamics.IsKMSState β ω)
    (h' : 𝓒.heisenbergDynamics.IsKMSState β ω') : ω = ω' := by
  have hsum (ω : (ofCStarAlgebra (Matrix ι ι ℂ)).State) :
      ∑ j, ω.extend (Matrix.single j j 1) = 1 := by
    rw [← map_sum, Matrix.sum_single_one, State.extend_one]
  have hdiag (i : ι) : ω.extend (Matrix.single i i 1) = ω'.extend (Matrix.single i i 1) := by
    calc ω.extend (Matrix.single i i 1)
        = ω.extend (Matrix.single i i 1) * ∑ j, ω'.extend (Matrix.single j j 1) := by
          rw [hsum, mul_one]
      _ = ∑ j, ω.extend (Matrix.single j j 1) * ω'.extend (Matrix.single i i 1) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [𝓒.extend_single_self_eq_of_isKMSState h i j,
            𝓒.extend_single_self_eq_of_isKMSState h' i j]
          ring
      _ = ω'.extend (Matrix.single i i 1) := by rw [← Finset.sum_mul, hsum, one_mul]
  have hext : ω.extend = ω'.extend := by
    ext A
    rw [Matrix.matrix_eq_sum_single A]
    simp only [map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_one (A i j), ← smul_eq_mul, ← Matrix.smul_single, map_smul, map_smul]
    obtain rfl | hij := eq_or_ne i j
    · rw [hdiag]
    · rw [𝓒.extend_single_eq_zero_of_isKMSState h hij,
        𝓒.extend_single_eq_zero_of_isKMSState h' hij]
  exact (State.complexEquiv _).injective (Subtype.ext hext)

end CanonicalEnsemble
