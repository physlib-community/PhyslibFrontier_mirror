/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.SymmetryGenerator.Basic
public import PhyslibFrontier.ClassicalMechanics.UnbrokenGenerators.Basic
public import PhyslibFrontier.ClassicalMechanics.UnbrokenSubgroup.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.Geometry.Manifold.GroupLieAlgebra
public import PhyslibFrontier.Mathematics.ForMathlib.Geometry.Manifold.IntegralCurve
public import PhyslibFrontier.Mathematics.ForMathlib.Geometry.Manifold.SmoothEmbedding
/-!

# The Lie algebra of the unbroken subgroup

## i. Overview

Let a Lie group `G` act linearly on a real vector space `E` of configurations by the representation
`ρ`. The unbroken subgroup `H` at a configuration `φ₀` consists of the symmetries that leave `φ₀`
unchanged. The unbroken generators are the elements `X` of the Lie algebra of `G` whose generator
`T` satisfies `T φ₀ = 0`. This file shows that they form the Lie algebra of `H`.

First, `X` is unbroken exactly when it is the velocity at the identity of a curve in `H`. One
direction follows by differentiating `ρ (γ t) φ₀ = φ₀` along the curve `γ`. For the other, start at
the identity and move with the left-invariant vector field of `X`. Then `ρ (γ t) φ₀` changes at
the rate `ρ (γ t) (T φ₀) = 0`, so the curve stays in `H`.

Second, the dimension of `H` is the number of independent unbroken generators. Here `H` is a
smoothly embedded submanifold of `G`. By the closed subgroup theorem this always holds for a
continuous action of a finite-dimensional Lie group. Mathlib does not have that theorem yet. We
therefore take the manifold structure of `H` as given.

## ii. Key results

- `ClassicalMechanics.mem_unbrokenGenerators_symmetryGenerator_iff_exists_curve` : the unbroken
  generators are the velocities at the identity of the curves in the unbroken subgroup.
- `ClassicalMechanics.range_mfderiv_unbrokenSubgroup_val_eq_unbrokenGenerators` : the tangent space
  at the identity of the unbroken subgroup is the space of unbroken generators.
- `ClassicalMechanics.finrank_unbrokenGenerators_symmetryGenerator` : the number of independent
  unbroken generators is the dimension of the unbroken subgroup.

## iii. Table of contents

- A. Curves in the unbroken subgroup
- B. The dimension of the unbroken subgroup

## iv. References

* J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127 (1962), 965–970,
  abstract and Section II (unbroken symmetry generators and the subgroup leaving the ground state
  invariant). <https://doi.org/10.1103/PhysRev.127.965>. [ref: goldstone_salam_weinberg_1962]
* C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Section 1.5.2, item 6 (the unbroken generators generate the subgroup that leaves the
  ground state unchanged). <https://ar5iv.labs.arxiv.org/html/hep-th/9808176#Ch1.S5.SS2>.
  [ref: burgess_goldstone_2000]

-/

public section

namespace ClassicalMechanics

open Manifold Module
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {K : Type*} [TopologicalSpace K] {I : ModelWithCorners ℝ F K}
  {G : Type*} [TopologicalSpace G] [ChartedSpace K G] [Group G]
  [LieGroup I (minSmoothness ℝ 3) G] [BoundarylessManifold I G]
  {ρ : G →* E →L[ℝ] E} {φ₀ : E}

/-!

## A. Curves in the unbroken subgroup

-/

omit [CompleteSpace F] [BoundarylessManifold I G] in
/-- An integral curve `γ` through the identity of the left-invariant vector field of an unbroken
generator `X` stays in the unbroken subgroup near the identity. -/
lemma eventually_mem_unbrokenSubgroup_of_isMIntegralCurveAt
    (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ) {X : GroupLieAlgebra I G}
    (hX : X ∈ unbrokenGenerators (symmetryGenerator I ρ) φ₀) {γ : ℝ → G} (hγ₀ : γ 0 = 1)
    (hγ : IsMIntegralCurveAt γ (mulInvariantVectorField X) 0) :
    ∀ᶠ t in 𝓝 0, γ t ∈ unbrokenSubgroup ρ φ₀ := by
  have : LieGroup I 1 G := .of_le (n := minSmoothness ℝ 3) (by simp)
  obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff_ball.mp hγ
  have hd : ∀ t ∈ Metric.ball (0 : ℝ) ε, HasDerivAt (fun s => ρ (γ s) φ₀) 0 t := fun t ht => by
    simpa [mem_unbrokenGenerators.mp hX] using HasDerivAt.clm_apply
      (hasDerivAt_mul_symmetryGenerator hρ (h t ht)) (hasDerivAt_const t φ₀)
  filter_upwards [Metric.ball_mem_nhds 0 hε] with t ht
  have hconst := Metric.isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℝ) ε).isPreconnected
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hd s hs).deriv) ht (Metric.mem_ball_self hε)
  simpa [hγ₀] using hconst

/-- An element `X` of the Lie algebra is an unbroken generator exactly when it is the velocity at
the identity of a continuously differentiable curve `γ` that stays in the unbroken subgroup near the
identity. -/
lemma mem_unbrokenGenerators_symmetryGenerator_iff_exists_curve
    (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ) {X : GroupLieAlgebra I G} :
    X ∈ unbrokenGenerators (symmetryGenerator I ρ) φ₀ ↔
      ∃ γ : ℝ → G, γ 0 = 1 ∧ ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ 0 ∧
        HasMFDerivAt 𝓘(ℝ, ℝ) I γ 0 (ContinuousLinearMap.toSpanSingleton ℝ X) ∧
        ∀ᶠ t in 𝓝 0, γ t ∈ unbrokenSubgroup ρ φ₀ := by
  refine ⟨fun hX => ?_, fun ⟨γ, hγ₀, _, hγ, hH⟩ => ?_⟩
  · have : LieGroup I 1 G := .of_le (n := minSmoothness ℝ 3) (by simp)
    have hv : ContMDiffAt I I.tangent 1
        (fun g : G => (⟨g, mulInvariantVectorField X g⟩ : TangentBundle I G)) 1 :=
      (contMDiffAt_mulInvariantVectorField X).of_le (by simp)
    obtain ⟨γ, hγ₀, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless 0 hv
    refine ⟨γ, hγ₀, hγ.contMDiffAt BoundarylessManifold.isInteriorPoint (hγ₀ ▸ hv), ?_,
      eventually_mem_unbrokenSubgroup_of_isMIntegralCurveAt hρ hX hγ₀ hγ⟩
    have h := hγ.hasMFDerivAt
    rw [hγ₀, mulInvariantVectorField_apply_one] at h
    exact h
  · have h := HasDerivAt.clm_apply (hasDerivAt_symmetryGenerator (hρ 1) hγ₀ hγ)
      (hasDerivAt_const 0 φ₀)
    have h' : HasDerivAt (fun t => ρ (γ t) φ₀) 0 0 :=
      HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const 0 φ₀) hH
    simpa using h.unique h'

/-!

## B. The dimension of the unbroken subgroup

-/

variable {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F']
  {K' : Type*} [TopologicalSpace K'] {J : ModelWithCorners ℝ F' K'}
  [ChartedSpace K' (unbrokenSubgroup ρ φ₀)]

/-- The tangent space at the identity of the unbroken subgroup, as a subspace of the Lie algebra of
the whole group, is the space of unbroken generators. -/
lemma range_mfderiv_unbrokenSubgroup_val_eq_unbrokenGenerators
    (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ)
    (hH : IsSmoothEmbedding J I 1 (Subtype.val : unbrokenSubgroup ρ φ₀ → G)) :
    LinearMap.range (mfderiv J I (Subtype.val : unbrokenSubgroup ρ φ₀ → G) 1).toLinearMap =
      unbrokenGenerators (symmetryGenerator I ρ) φ₀ := by
  ext X
  refine ⟨?_, fun hX => ?_⟩
  · rintro ⟨Y, rfl⟩
    have hφ₀ : MDifferentiableAt I 𝓘(ℝ, E) (fun g => ρ g φ₀) (1 : G) :=
      (ContinuousLinearMap.apply ℝ E φ₀).differentiableAt.mdifferentiableAt.comp (1 : G) (hρ 1)
    have h := (hφ₀.hasMFDerivAt.comp (1 : unbrokenSubgroup ρ φ₀)
      (hH.contMDiff.mdifferentiable one_ne_zero 1).hasMFDerivAt).mfderiv
    have hconst : (fun g => ρ g φ₀) ∘ (Subtype.val : unbrokenSubgroup ρ φ₀ → G) = fun _ => φ₀ :=
      funext fun g => g.2
    rw [hconst, mfderiv_const] at h
    rw [mem_unbrokenGenerators, ← mfderiv_apply_eq_symmetryGenerator (hρ 1)]
    exact (congrArg (· Y) h).symm
  · obtain ⟨γ, hγ₀, hγ₁, hγ, h⟩ :=
      (mem_unbrokenGenerators_symmetryGenerator_iff_exists_curve hρ).mp hX
    exact hH.exists_mfderiv_eq_of_hasMFDerivAt one_ne_zero (x := 1) hγ₀.symm hγ₁ hγ
      (h.mono fun t ht => ⟨⟨γ t, ht⟩, rfl⟩)

/-- The number of independent unbroken generators is the dimension of the unbroken subgroup. -/
lemma finrank_unbrokenGenerators_symmetryGenerator (hρ : MDifferentiable I 𝓘(ℝ, E →L[ℝ] E) ρ)
    (hH : IsSmoothEmbedding J I 1 (Subtype.val : unbrokenSubgroup ρ φ₀ → G)) :
    finrank ℝ (unbrokenGenerators (symmetryGenerator I ρ) φ₀) = finrank ℝ F' := by
  rw [← range_mfderiv_unbrokenSubgroup_val_eq_unbrokenGenerators hρ hH]
  exact LinearMap.finrank_range_of_inj (hH.isImmersion.mfderiv_injective one_ne_zero 1)

end ClassicalMechanics
