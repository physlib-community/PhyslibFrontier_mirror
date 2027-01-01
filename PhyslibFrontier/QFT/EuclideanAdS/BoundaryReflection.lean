/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-!

# The reflection through the boundary of Euclidean AdS₄

## i. Overview

The reflection through the boundary hyperplane negates the last coordinate `X 3` of a point `X`
of `Space 4`. It exchanges the bulk of Euclidean AdS₄ with its mirror image. It gives the method
of images for integrals.

## ii. Key results

- `EuclideanAdS.boundaryReflection` is the reflection through the boundary.
- `EuclideanAdS.lintegral_eq_two_mul_setLIntegral_upperHalfSpace` is the method of images
  for integrals.

## iii. Table of contents

- A. The reflection
- B. The method of images

## iv. References

* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 2, equations
  (2.2) and (2.3). <https://ar5iv.labs.arxiv.org/html/2201.09626#S2>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace EuclideanAdS

/-!

## A. The reflection

-/

/-- The reflection of four-dimensional Euclidean space through the boundary hyperplane of
Euclidean AdS₄, which negates the last coordinate. -/
def boundaryReflection : Space 4 ≃ₗᵢ[ℝ] Space 4 :=
  (ℝ ∙ (Space.basis (3 : Fin 4)))ᗮ.reflection

@[simp]
lemma boundaryReflection_apply_three (X : Space 4) : boundaryReflection X 3 = -X 3 := by
  have h : boundaryReflection (Space.basis 3) = -Space.basis 3 :=
    Submodule.reflection_orthogonalComplement_singleton_eq_neg _
  rw [← Space.basis_inner, ← boundaryReflection.inner_map_map, h,
    show boundaryReflection (boundaryReflection X) = X from
      Submodule.reflection_reflection _ X,
    inner_neg_left, Space.basis_inner]

@[simp]
lemma boundaryReflection_boundaryPoint (y : Space 3) :
    boundaryReflection (boundaryPoint y) = boundaryPoint y := by
  refine Submodule.reflection_mem_subspace_eq_self ?_
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Space.basis_inner,
    boundaryPoint_apply_three]

/-!

## B. The method of images

-/

/-- The integral over all of four-dimensional space of a function unchanged by reflection
through the boundary hyperplane of Euclidean AdS₄ is twice its integral over the bulk of
Euclidean AdS₄. -/
lemma lintegral_eq_two_mul_setLIntegral_upperHalfSpace {f : Space 4 → ℝ≥0∞}
    (hf : ∀ X, f (boundaryReflection X) = f X) :
    ∫⁻ X, f X = 2 * ∫⁻ X in upperHalfSpace, f X := by
  have hc : upperHalfSpaceᶜ =ᵐ[volume] boundaryReflection ⁻¹' upperHalfSpace := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp volume_range_boundaryPoint] with X hX
    have hX3 : X 3 ≠ 0 := fun h => hX (mem_range_boundaryPoint_iff.mpr h)
    rw [mem_compl_iff, mem_preimage, mem_upperHalfSpace, mem_upperHalfSpace,
      boundaryReflection_apply_three, neg_pos, not_lt]
    exact ⟨fun h => lt_of_le_of_ne h hX3, le_of_lt⟩
  have h : ∫⁻ X in upperHalfSpaceᶜ, f X = ∫⁻ X in upperHalfSpace, f X := by
    have he := boundaryReflection.measurePreserving.setLIntegral_comp_preimage_emb
      boundaryReflection.toMeasurableEquiv.measurableEmbedding f upperHalfSpace
    simp only [hf] at he
    rw [setLIntegral_congr hc, he]
  rw [← lintegral_add_compl f measurableSet_upperHalfSpace, h, two_mul]

end EuclideanAdS
