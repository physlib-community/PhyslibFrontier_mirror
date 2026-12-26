/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.SymmetryGenerator.GoldstoneTheorem
public import PhyslibFrontier.ClassicalMechanics.UnbrokenSubgroup.LieAlgebra
/-!

# The number of massless modes from the unbroken subgroup

## i. Overview

Let a Lie group `G` act linearly on a finite-dimensional real inner product space of configurations
and leave a potential `V` invariant. Let `φ₀` be an equilibrium of `V`, for example a minimum. The
unbroken subgroup `H` consists of the symmetries that leave `φ₀` unchanged. Goldstone's theorem
gives one massless mode for each independent broken generator, and there are `dim G - dim H` of
them. So at least `dim G - dim H` eigenvalues of the mass matrix vanish, counted with multiplicity.

The manifold structure of `H` as a smoothly embedded submanifold of `G` is taken as given (see
`UnbrokenSubgroup/LieAlgebra.lean`). In the Lean code `F` and `F'` are the vector spaces on which
the coordinates of `G` and `H` take their values, so `dim G` is `finrank ℝ F` and `dim H` is
`finrank ℝ F'`.

## ii. Key results

- `ClassicalMechanics.finrank_sub_finrank_le_card_eigenvalues_massMatrix_eq_zero` : the mass matrix
  has at least `dim G - dim H` zero eigenvalues.

## iii. Table of contents

- A. The number of massless modes

## iv. References

* J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127 (1962), 965–970,
  abstract (proofs of Goldstone's conjecture in quantum field theory).
  <https://doi.org/10.1103/PhysRev.127.965>. [ref: goldstone_salam_weinberg_1962]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (every generator that does not leave the minimum unchanged gives a zero eigenvalue of the mass
  matrix). [ref: peskin_schroeder_qft]

-/

public section

namespace ClassicalMechanics

open Manifold Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ F K}
  {G : Type*} [TopologicalSpace G] [ChartedSpace K G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [BoundarylessManifold I G]
  {ρ : G →* E →L[ℝ] E} {V : E → ℝ} {φ₀ : E}
variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J : ModelWithCorners ℝ F' K'}
  [ChartedSpace K' (unbrokenSubgroup ρ φ₀)]

/-!

## A. The number of massless modes

-/

/-- When a Lie group leaves the potential `V` invariant, the mass matrix at an equilibrium `φ₀` has
at least as many zero eigenvalues, counted with multiplicity, as the dimension of the group minus
the dimension of the unbroken subgroup. -/
lemma finrank_sub_finrank_le_card_eigenvalues_massMatrix_eq_zero
    (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ)
    (hH : IsSmoothEmbedding J I 1 (Subtype.val : unbrokenSubgroup ρ φ₀ → G))
    (hV : ContDiff ℝ 2 V) (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : fderiv ℝ V φ₀ = 0)
    {n : ℕ} (hn : finrank ℝ E = n) :
    finrank ℝ F - finrank ℝ F' ≤
      Finset.card
        {i | (massMatrix_isSymmetric (φ₀ := φ₀) hV.contDiffAt).eigenvalues hn i = 0} := by
  have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  rw [card_eigenvalues_massMatrix_eq_zero_eq_finrank_ker hV.contDiffAt,
    ← finrank_unbrokenGenerators_symmetryGenerator hρ hH]
  exact finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix
    (hρ 1) hV hVρ hφ₀

end ClassicalMechanics
