/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique
/-!

# Integral curves are continuously differentiable

## i. Overview

An integral curve of a vector field on a manifold is a curve whose velocity at each point is the
value of the vector field there. Mathlib defines local integral curves as differentiable curves.
This file shows that a local integral curve of a `C¹` vector field is itself `C¹`.

## ii. Key results

- `IsMIntegralCurveAt.contMDiffAt` : a local integral curve of a `C¹` vector field is `C¹`.

## iii. Table of contents

- A. Regularity of integral curves

## iv. References

There are no references for this file.

-/

public section

open scoped Manifold Topology

/-!

## A. Regularity of integral curves

-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {γ : ℝ → M} {v : (x : M) → TangentSpace I x} {t₀ : ℝ}

/-- If the vector field `v` is continuously differentiable at the interior point `γ t₀`, then its
local integral curve `γ` is continuously differentiable at the time `t₀`. -/
lemma IsMIntegralCurveAt.contMDiffAt (hγ : IsMIntegralCurveAt γ v t₀)
    (hγt₀ : I.IsInteriorPoint (γ t₀))
    (hv : ContMDiffAt I I.tangent 1 (fun x => (⟨x, v x⟩ : TangentBundle I M)) (γ t₀)) :
    ContMDiffAt 𝓘(ℝ, ℝ) I 1 γ t₀ := by
  refine contMDiffAt_iff_target.mpr ⟨hγ.continuousAt, contMDiffAt_iff_contDiffAt.mpr ?_⟩
  set v' : E → E := fun x =>
    tangentCoordChange I ((extChartAt I (γ t₀)).symm x) (γ t₀) ((extChartAt I (γ t₀)).symm x)
      (v ((extChartAt I (γ t₀)).symm x)) with hv'
  have hv'c : ContDiffAt ℝ 1 v' (extChartAt I (γ t₀) (γ t₀)) :=
    ((contMDiffAt_iff.mp hv).2.contDiffAt (range_mem_nhds_isInteriorPoint hγt₀)).snd
  have hcont := ((continuousAt_extChartAt (γ t₀)).comp hγ.continuousAt).eventually
    (hv'c.eventually (by simp))
  have hsrc := hγ.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (I := I) (γ t₀))
  have hderiv : ∀ᶠ t in 𝓝 t₀,
      HasDerivAt (extChartAt I (γ t₀) ∘ γ) (v' ((extChartAt I (γ t₀) ∘ γ) t)) t := by
    filter_upwards [hsrc, hγ.eventually_hasDerivAt] with t ht h
    refine h.congr_deriv ?_
    simp only [hv', Function.comp_apply]
    rw [PartialEquiv.left_inv _ (Set.mem_preimage.mp ht)]
  obtain ⟨u, hu, h⟩ := (hderiv.and hcont).exists_mem
  refine contDiffAt_one_iff.mpr ⟨fun t => ContinuousLinearMap.toSpanSingleton ℝ
    (v' ((extChartAt I (γ t₀) ∘ γ) t)), u, hu, fun t ht => ContinuousAt.continuousWithinAt ?_,
    fun t ht => (h t ht).1.hasFDerivAt⟩
  exact (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp
    (ContinuousAt.comp (h t ht).2.continuousAt (h t ht).1.continuousAt)
