/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.SmoothEmbedding
/-!

# Lifting maps through a smooth embedding

## i. Overview

A smooth embedding `f : M → N` identifies the manifold `M` with a submanifold of `N`. This file
shows that a `C^n` map into `N` with values in this submanifold comes from a `C^n` map into `M`.
It follows that the velocity of a curve in the submanifold is tangent to the submanifold.

## ii. Key results

- `Manifold.IsSmoothEmbedding.exists_contMDiffAt_comp_eventuallyEq` : a `C^n` map with values in
  the range of a smooth embedding lifts to a `C^n` map.
- `Manifold.IsSmoothEmbedding.exists_mfderiv_eq_of_hasMFDerivAt` : the velocity of a curve in the
  range of a smooth embedding lies in the range of the derivative of the embedding.

## iii. Table of contents

- A. Lifting maps
- B. Velocities of curves

## iv. References

There are no references for this file.

-/

public section

open scoped Manifold Topology ContDiff

namespace Manifold.IsSmoothEmbedding

/-!

## A. Lifting maps

-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E E' E'' : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] [NormedAddCommGroup E''] [NormedSpace 𝕜 E'']
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners 𝕜 E H} {J : ModelWithCorners 𝕜 E' H'} {K : ModelWithCorners 𝕜 E'' H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace H' N] [TopologicalSpace P] [ChartedSpace H'' P]
  {n : ℕ∞ω} {f : M → N}

/-- If `g` is a `C^n` map at `p` whose values near `p` lie in the range of a `C^n` embedding `f`,
then near `p` it is the composition of `f` with a map that is `C^n` at `p`. -/
lemma exists_contMDiffAt_comp_eventuallyEq (hf : IsSmoothEmbedding I J n f) {g : P → N} {p : P}
    {x : M} (hx : f x = g p) (hg : ContMDiffAt K J n g p) (h : ∀ᶠ q in 𝓝 p, g q ∈ Set.range f) :
    ∃ g' : P → M, g' p = x ∧ ContMDiffAt K I n g' p ∧ f ∘ g' =ᶠ[𝓝 p] g := by
  have : Nonempty M := ⟨x⟩
  have hg' : f ∘ (Function.invFun f ∘ g) =ᶠ[𝓝 p] g := h.mono fun q hq => Function.invFun_eq hq
  refine ⟨Function.invFun f ∘ g, hf.isEmbedding.injective (hg'.self_of_nhds.trans hx.symm), ?_, hg'⟩
  exact (ContMDiffAt.iff_comp_isImmersionAt (hf.isImmersion.isImmersionAt _)).mpr
    ⟨hf.isEmbedding.continuousAt_iff.mpr (hg.continuousAt.congr hg'.symm),
      hg.congr_of_eventuallyEq hg'⟩

/-!

## B. Velocities of curves

-/

/-- If a curve `γ` is `C^n` at `t₀` with `n ≠ 0`, and it stays in the range of a `C^n` embedding `f`
near `t₀`, then its velocity at `t₀` lies in the range of the derivative of `f`. -/
lemma exists_mfderiv_eq_of_hasMFDerivAt (hf : IsSmoothEmbedding I J n f) (hn : n ≠ 0)
    {γ : 𝕜 → N} {t₀ : 𝕜} {x : M} (hx : f x = γ t₀) {X : TangentSpace J (f x)}
    (hγ : ContMDiffAt 𝓘(𝕜, 𝕜) J n γ t₀)
    (hX : HasMFDerivAt 𝓘(𝕜, 𝕜) J γ t₀ (ContinuousLinearMap.toSpanSingleton 𝕜 X))
    (h : ∀ᶠ t in 𝓝 t₀, γ t ∈ Set.range f) :
    ∃ Y : TangentSpace I x, mfderiv I J f x Y = X := by
  obtain ⟨δ, rfl, hδ, hδγ⟩ := hf.exists_contMDiffAt_comp_eventuallyEq hx hγ h
  have hd := (hf.contMDiff.mdifferentiable hn (δ t₀)).hasMFDerivAt.comp t₀
    (hδ.mdifferentiableAt hn).hasMFDerivAt
  have hX' := hasMFDerivAt_unique (hd.congr_of_eventuallyEq hδγ.symm) hX
  exact ⟨mfderiv 𝓘(𝕜, 𝕜) I δ t₀ (1 : 𝕜), (congrArg (· (1 : 𝕜)) hX').trans (one_smul 𝕜 X)⟩

end Manifold.IsSmoothEmbedding
