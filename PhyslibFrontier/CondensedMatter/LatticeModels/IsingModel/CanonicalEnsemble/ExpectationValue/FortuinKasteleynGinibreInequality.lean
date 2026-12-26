/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.Basic
public import Mathlib.Combinatorics.SetFamily.FourFunctions
/-!

# The Fortuin–Kasteleyn–Ginibre inequality for the Ising model

## i. Overview

In a ferromagnet a spin pointing up favours spin up at its neighbours. An increasing observable is
one whose value does not decrease when spins are flipped from down to up. The value of the spin at
a site is an example.

The Fortuin–Kasteleyn–Ginibre (FKG) inequality says that any two increasing observables have
non-negative covariance in the Gibbs distribution of a finite region. This holds for every boundary
condition. In particular the spins at any two sites have non-negative covariance.

## ii. Key results

- `IsingModel.fortuin_kasteleyn_ginibre_inequality` : the FKG inequality, two increasing
  observables have non-negative covariance.
- `IsingModel.expectationValue_toReal_mul_expectationValue_toReal_le` : the spins at two sites have
  non-negative covariance.

## iii. Table of contents

- A. The FKG inequality
- B. The covariance of two spins

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Theorem 4.11](https://arxiv.org/html/math/9905031#S4.Thmthm11) (the FKG inequality,
  credited there to Fortuin, Kasteleyn and Ginibre) and
  [Lemma 4.13](https://arxiv.org/html/math/9905031#S4.Thmthm13) (its application to the Ising
  model). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open CanonicalEnsemble IsingSpin

variable {V : Type} [DecidableEq V] {I : IsingModel V} (Λ : Finset V)
  (kB : BoltzmannConstant) (T : Temperature) {f g : (V → IsingSpin) → ℝ}

/-! ## A. The FKG inequality -/

/-- The Fortuin–Kasteleyn–Ginibre (FKG) inequality states that two increasing observables `f` and
`g` have non-negative covariance in the Gibbs distribution of a finite region of a ferromagnet with
any boundary condition. -/
lemma fortuin_kasteleyn_ginibre_inequality (hJ : 0 ≤ I.coupling) (τ : V → IsingSpin)
    (hf : Monotone f) (hg : Monotone g) :
    I.expectationValue Λ τ kB T f * I.expectationValue Λ τ kB T g ≤
      I.expectationValue Λ τ kB T (f * g) := by
  have key := fkg _ _ _ (probability_nonneg_finite kB (I.canonicalEnsemble Λ τ) T)
    (apply_withBoundaryCondition_sub_down_nonneg hf τ)
    (apply_withBoundaryCondition_sub_down_nonneg hg τ)
    (apply_withBoundaryCondition_sub_down_monotone hf τ)
    (apply_withBoundaryCondition_sub_down_monotone hg τ)
    (canonicalEnsemble_probability_mul_le_inf_mul_sup Λ kB T hJ le_rfl)
  set η := withBoundaryCondition (fun _ : Λ => down) τ
  have hcross : ∑ σ, (I.canonicalEnsemble Λ τ).probability kB T σ * f η *
      g (withBoundaryCondition σ τ) = f η * ∑ σ, (I.canonicalEnsemble Λ τ).probability kB T σ *
      g (withBoundaryCondition σ τ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, ← Finset.sum_mul, ← mul_assoc,
    sum_probability_eq_one, hcross] at key
  simp only [expectationValue_eq_sum, Pi.mul_apply, ← mul_assoc]
  linarith

/-! ## B. The covariance of two spins -/

/-- In a ferromagnet the spins at two sites `x` and `y` have non-negative covariance in a finite
region with any boundary condition. -/
lemma expectationValue_toReal_mul_expectationValue_toReal_le (hJ : 0 ≤ I.coupling)
    (τ : V → IsingSpin) (x y : V) :
    I.expectationValue Λ τ kB T (fun σ => (σ x).toReal) *
        I.expectationValue Λ τ kB T (fun σ => (σ y).toReal) ≤
      I.expectationValue Λ τ kB T fun σ => (σ x).toReal * (σ y).toReal :=
  fortuin_kasteleyn_ginibre_inequality Λ kB T hJ τ (fun _ _ h => toReal_monotone (h x))
    fun _ _ h => toReal_monotone (h y)

end IsingModel

end Physlib.CondensedMatter
