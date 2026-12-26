/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.GoldstoneModes.Massless
public import PhyslibFrontier.ClassicalMechanics.SymmetryGenerator.Basic
/-!

# Goldstone's theorem for a symmetry group

## i. Overview

Let a Lie group `G` act linearly on a real vector space `E` of configurations by the
representation `ρ`. Suppose the group leaves a potential `V` invariant, `V (ρ g φ) = V φ`. Let
`φ₀` be an equilibrium of `V`, for example a minimum. Goldstone's theorem says that `T φ₀` lies in
the kernel of the Hessian of `V` at `φ₀`, for every generator `T` of the group. With an inner
product on `E`, let `M` be the mass matrix of `V` at `φ₀`. Then every generator gives a massless
mode, `M (T φ₀) = 0`.

The unbroken generators are those with `T φ₀ = 0`. We write `𝔥` for the space of elements of the
Lie algebra with unbroken generators. The other generators move `φ₀`, and give `dim G - dim 𝔥`
independent massless modes. So the kernel of the mass matrix has at least this dimension.

## ii. Key results

- `ClassicalMechanics.fderiv_fderiv_symmetryGenerator_apply_eq_zero` : every generator moves an
  equilibrium in a direction in the kernel of the Hessian of the potential.
- `ClassicalMechanics.symmetryGenerator_goldstone_theorem` : Goldstone's theorem for the
  generators of a Lie group that leaves the potential invariant.
- `finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix` :
  the mass matrix has at least `dim G - dim 𝔥` independent zero modes.

## iii. Table of contents

- A. The kernel of the Hessian
- B. Goldstone's theorem for a symmetry group
- C. The number of massless modes

## iv. References

* J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127 (1962), 965–970,
  abstract (proofs of Goldstone's conjecture in quantum field theory).
  <https://doi.org/10.1103/PhysRev.127.965>. [ref: goldstone_salam_weinberg_1962]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (Goldstone's theorem for a classical potential, where every generator that does not leave the
  minimum unchanged gives a zero eigenvalue of the mass matrix). [ref: peskin_schroeder_qft]
* C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Section 1.5.3 (one massless Goldstone mode for each broken generator).
  <https://ar5iv.labs.arxiv.org/html/hep-th/9808176#Ch1.S5.SS3>. [ref: burgess_goldstone_2000]

-/

@[expose] public section

namespace ClassicalMechanics

open Module
open scoped Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-!

## A. The kernel of the Hessian

-/

/-- When a Lie group leaves the potential `V` invariant, every generator of the group moves an
equilibrium `φ₀` of `V` in a direction that lies in the kernel of the Hessian of `V`. -/
lemma fderiv_fderiv_symmetryGenerator_apply_eq_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : G →* E →L[ℝ] E} {V : E → ℝ} {φ₀ : E}
    (hρ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) ρ 1) (hV : ContDiff ℝ 2 V)
    (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : fderiv ℝ V φ₀ = 0) (X : GroupLieAlgebra I G) :
    fderiv ℝ (fderiv ℝ V) φ₀ (symmetryGenerator I ρ X φ₀) = 0 :=
  (isInfinitesimalSymmetry_symmetryGenerator hρ (hV.differentiable two_ne_zero) hVρ
    X).fderiv_fderiv_apply_eq_zero hV.contDiffAt hφ₀

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ρ : G →* E →L[ℝ] E} {V : E → ℝ} {φ₀ : E}

/-!

## B. Goldstone's theorem for a symmetry group

-/

/-- Goldstone's theorem for a symmetry group. When a Lie group leaves the potential `V` invariant,
every generator of the group moves an equilibrium `φ₀` of `V` along a massless mode. -/
lemma symmetryGenerator_goldstone_theorem [CompleteSpace E]
    (hρ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) ρ 1) (hV : ContDiff ℝ 2 V)
    (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : fderiv ℝ V φ₀ = 0) (X : GroupLieAlgebra I G) :
    massMatrix V φ₀ (symmetryGenerator I ρ X φ₀) = 0 :=
  (isInfinitesimalSymmetry_symmetryGenerator hρ (hV.differentiable two_ne_zero) hVρ
    X).goldstone_theorem hV.contDiffAt hφ₀

/-!

## C. The number of massless modes

-/

/-- When a Lie group leaves the potential `V` invariant, the mass matrix at an equilibrium has at
least as many independent zero modes as the dimension of the group minus the number of independent
unbroken generators. -/
lemma finrank_sub_finrank_unbrokenGenerators_symmetryGenerator_le_finrank_ker_massMatrix
    [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] (hρ : MDifferentiableAt I 𝓘(ℝ, E →L[ℝ] E) ρ 1)
    (hV : ContDiff ℝ 2 V) (hVρ : ∀ g φ, V (ρ g φ) = V φ) (hφ₀ : fderiv ℝ V φ₀ = 0) :
    finrank ℝ (GroupLieAlgebra I G) - finrank ℝ (unbrokenGenerators (symmetryGenerator I ρ) φ₀) ≤
      finrank ℝ (LinearMap.ker (massMatrix V φ₀ : E →ₗ[ℝ] E)) := by
  have : FiniteDimensional ℝ (GroupLieAlgebra I G) := ‹FiniteDimensional ℝ F›
  rw [← finrank_goldstoneModes_add_finrank_unbrokenGenerators (ρ := symmetryGenerator I ρ)
    (φ₀ := φ₀), Nat.add_sub_cancel]
  exact finrank_goldstoneModes_le_finrank_ker_massMatrix
    (isInfinitesimalSymmetry_symmetryGenerator hρ (hV.differentiable two_ne_zero) hVρ)
    hV.contDiffAt hφ₀

end ClassicalMechanics
