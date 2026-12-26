/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions
/-!

# Monotonicity of expectation values in the boundary condition

## i. Overview

In a ferromagnet a boundary spin pointing up favours spin up inside the region. So raising spins of
the boundary condition does not decrease the expectation value of an increasing observable, one
which does not decrease when spins are flipped from down to up. The boundary conditions with every
spin up and with every spin down therefore give the largest and the smallest expectation values.

A region with all boundary spins up feels less of this boundary when it grows. The expectation
value of an increasing observable then does not increase. With all boundary spins down it does
not decrease.

## ii. Key results

- `IsingModel.expectationValue_mono_boundaryCondition` : a higher boundary condition gives a
  larger expectation value of an increasing observable.
- `IsingModel.antitone_expectationValue_up` : with all boundary spins up, the expectation value
  does not increase when the region grows.
- `IsingModel.monotone_expectationValue_down` : with all boundary spins down, the expectation
  value does not decrease when the region grows.

## iii. Table of contents

- A. Dependence on the boundary condition
- B. Dependence on the region

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Lemma 4.13](https://arxiv.org/html/math/9905031#S4.Thmthm13) (monotonicity in the boundary
  condition), [equation (13)](https://arxiv.org/html/math/9905031#S4.E13) (the extreme boundary
  conditions) and [equation (14)](https://arxiv.org/html/math/9905031#S4.E14) (monotonicity in the
  region). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open CanonicalEnsemble IsingSpin

variable {V : Type} [DecidableEq V] {I : IsingModel V} (Λ : Finset V)
  (kB : BoltzmannConstant) (T : Temperature) {f : (V → IsingSpin) → ℝ}

/-! ## A. Dependence on the boundary condition -/

/-- In a ferromagnet, raising the boundary condition from `τ` to `τ'` does not decrease the
expectation value of an increasing observable `f`. -/
lemma expectationValue_mono_boundaryCondition (hJ : 0 ≤ I.coupling) {τ τ' : V → IsingSpin}
    (hτ : τ ≤ τ') (hf : Monotone f) :
    I.expectationValue Λ τ kB T f ≤ I.expectationValue Λ τ' kB T f := by
  have key := holley _ _ _ (apply_withBoundaryCondition_sub_down_nonneg hf τ')
    (probability_nonneg_finite kB (I.canonicalEnsemble Λ τ) T)
    (probability_nonneg_finite kB (I.canonicalEnsemble Λ τ') T)
    (apply_withBoundaryCondition_sub_down_monotone hf τ')
    (by rw [sum_probability_eq_one, sum_probability_eq_one])
    (canonicalEnsemble_probability_mul_le_inf_mul_sup Λ kB T hJ hτ)
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, sum_probability_eq_one,
    sub_le_sub_iff_right] at key
  rw [expectationValue_eq_sum, expectationValue_eq_sum]
  refine (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left
    (hf (withBoundaryCondition_mono le_rfl hτ)) (probability_nonneg_finite kB _ T σ)).trans ?_
  simpa only [mul_comm] using key

/-! ## B. Dependence on the region -/

/-- In a ferromagnet with all boundary spins up, the expectation value of an increasing observable
`f` does not increase when the region grows. -/
lemma antitone_expectationValue_up (hJ : 0 ≤ I.coupling) (hf : Monotone f) :
    Antitone fun Λ : Finset V => I.expectationValue Λ (fun _ => up) kB T f := by
  intro Λ Λ' h
  dsimp only
  rw [← expectationValue_expectationValue_of_subset I _ kB T h f]
  exact (I.expectationValue_mono Λ' _ kB T fun η =>
    expectationValue_mono_boundaryCondition Λ kB T hJ (fun x => le_up (η x)) hf).trans_eq
    (I.expectationValue_const _ _ _ _ _)

/-- In a ferromagnet with all boundary spins down, the expectation value of an increasing
observable `f` does not decrease when the region grows. -/
lemma monotone_expectationValue_down (hJ : 0 ≤ I.coupling) (hf : Monotone f) :
    Monotone fun Λ : Finset V => I.expectationValue Λ (fun _ => down) kB T f := by
  intro Λ Λ' h
  dsimp only
  rw [← expectationValue_expectationValue_of_subset I _ kB T h f]
  exact (I.expectationValue_const _ _ _ _ _).symm.trans_le
    (I.expectationValue_mono Λ' _ kB T fun η =>
      expectationValue_mono_boundaryCondition Λ kB T hJ (fun x => down_le (η x)) hf)

end IsingModel

end Physlib.CondensedMatter
