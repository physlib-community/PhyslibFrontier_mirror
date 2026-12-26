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
the time evolution and the expectation values. This file shows that the Heisenberg dynamics of an
ensemble with finitely many microstates has at most one KMS state at each inverse temperature `β`.

For any state `ω`, the thermal correlation `z ↦ ω(A (heisenbergEvolution z B))` is analytic at
every complex time `z`. It is bounded on the strip of complex times whose imaginary part lies
between `0` and `ℏβ`. In a KMS state the analytic continuation in the KMS condition is unique, so
the two agree on the strip. At the time `iℏβ` this gives
`ω(B A) = ω(A (heisenbergEvolution (iℏβ) B))`.

Apply this to the transition operators `|i⟩⟨j|` between energy eigenstates. The off-diagonal ones
have expectation value zero. The occupations of two energy eigenstates have the ratio
`e^{-β(E_i - E_j)}`, the ratio of their Boltzmann factors. The occupations add up to one, so they
are fixed, and with them the state.

## ii. Key results

* `CanonicalEnsemble.extend_mul_eq_extend_mul_heisenbergEvolution` says that in a KMS state,
  moving an observable from the left to the right of another evolves it for the time `iℏβ`.
* `CanonicalEnsemble.extend_single_self_eq_of_isKMSState` says that in a KMS state the
  occupations of the energy eigenstates have the ratios of their Boltzmann factors.
* `CanonicalEnsemble.eq_of_isKMSState` says that there is at most one KMS state at each inverse
  temperature.

## iii. Table of contents

- A. The KMS identity at imaginary time
- B. Uniqueness of the KMS state

## iv. References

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
    ω.extend (B * A) = ω.extend (A * 𝓒.heisenbergEvolution (I * ℏ * β) B) := by
  let φ := ω.extend.toLinearMap.comp (LinearMap.mulLeft ℂ A)
  have hd := 𝓒.differentiable_apply_heisenbergEvolution φ B
  simpa [φ] using (h.apply_add_eq_extend_evolution_mul hd.differentiableOn
    hd.continuous.continuousOn (𝓒.isBounded_apply_heisenbergEvolution φ B _) (fun t => rfl) 0).symm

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
