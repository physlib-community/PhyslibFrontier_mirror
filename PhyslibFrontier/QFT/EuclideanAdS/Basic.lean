/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Basic
public import Physlib.SpaceAndTime.Space.Slice
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
/-!

# Euclidean anti-de Sitter space, its bulk and its boundary

## i. Overview

Euclidean anti-de Sitter space of dimension `d + 1` is covered by a radial coordinate `z > 0`
and a boundary position `x` in `d`-dimensional Euclidean space. Its metric is
`ds² = (radius²/z²)(dz² + dx²)`, where `radius` is the anti-de Sitter radius. The conformal
boundary lies at `z = 0`.

In particular, in Poincaré coordinates, Euclidean AdS₄ with unit radius is the half of
four-dimensional Euclidean space where the last coordinate `X 3` of a point `X` of `Space 4` is
positive. Its metric is the flat metric divided by `X 3 ^ 2`. Its boundary is the hyperplane
`X 3 = 0`, and we describe boundary positions by `Space 3`.

## ii. Key results

- `EuclideanAdS` is the space of dimension `d + 1`, specified by its radius.
- `EuclideanAdS.upperHalfSpace` is the bulk of AdS₄ and `EuclideanAdS.boundaryPoint` embeds its
  boundary.
- `EuclideanAdS.mem_range_boundaryPoint_iff` says the boundary is the hyperplane `X 3 = 0`.
- `EuclideanAdS.volume_range_boundaryPoint` says the boundary has zero volume.

## iii. Table of contents

- A. The space
- B. Boundary points and the bulk of AdS₄

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (3), the metric.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>. [ref: freedman_mathur_matusis_rastelli_1999]
* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 2, equations
  (2.2) and (2.3). <https://ar5iv.labs.arxiv.org/html/2201.09626#S2>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

/-!

## A. The space

-/

/-- Euclidean anti-de Sitter space of dimension `d + 1`, specified by its radius. -/
structure EuclideanAdS (d : ℕ) where
  /-- The anti-de Sitter radius. -/
  radius : ℝ
  /-- The anti-de Sitter radius is positive. -/
  radius_pos : 0 < radius

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d)

lemma radius_ne_zero : A.radius ≠ 0 := A.radius_pos.ne'

/-!

## B. Boundary points and the bulk of AdS₄

-/

/-- The point of the boundary hyperplane of Euclidean AdS₄, where the last coordinate
vanishes, with boundary position `y`. -/
def boundaryPoint (y : Space 3) : Space 4 := (Space.slice 3).symm (0, y)

/-- The bulk of Euclidean AdS₄ in Poincaré coordinates, the region where the last coordinate
is positive. -/
def upperHalfSpace : Set (Space 4) := {X | 0 < X 3}

@[simp]
lemma mem_upperHalfSpace {X : Space 4} : X ∈ upperHalfSpace ↔ 0 < X 3 := Iff.rfl

lemma measurableSet_upperHalfSpace : MeasurableSet upperHalfSpace :=
  measurableSet_lt measurable_const (Space.eval_continuous 3).measurable

@[simp]
lemma boundaryPoint_apply_three (y : Space 3) : boundaryPoint y 3 = 0 :=
  Space.slice_symm_apply_self 3 0 y

/-- Distinct boundary positions give distinct points of the boundary hyperplane of Euclidean
AdS₄. -/
lemma boundaryPoint_injective : Function.Injective boundaryPoint :=
  (Space.slice 3).symm.injective.comp (Prod.mk_right_injective 0)

/-- The distance in four-dimensional Euclidean space between two points of the boundary
hyperplane of Euclidean AdS₄ is the distance between their boundary positions. -/
lemma norm_boundaryPoint_sub_boundaryPoint (y y' : Space 3) :
    ‖boundaryPoint y - boundaryPoint y'‖ = ‖y - y'‖ := by
  rw [boundaryPoint, boundaryPoint, ← map_sub, Prod.mk_sub_mk, sub_zero,
    Space.norm_slice_symm_eq, norm_zero, zero_pow two_ne_zero, zero_add,
    Real.sqrt_sq (norm_nonneg _)]

/-- The embedding of the boundary of Euclidean AdS₄ into four-dimensional Euclidean space
preserves distances. -/
lemma isometry_boundaryPoint : Isometry boundaryPoint :=
  Isometry.of_dist_eq fun y y' => by
    rw [dist_eq_norm, dist_eq_norm, norm_boundaryPoint_sub_boundaryPoint]

/-- The boundary of Euclidean AdS₄ in Poincaré coordinates is the hyperplane where the last
coordinate vanishes. -/
lemma mem_range_boundaryPoint_iff {X : Space 4} : X ∈ range boundaryPoint ↔ X 3 = 0 := by
  refine ⟨fun ⟨y, hy⟩ => hy ▸ boundaryPoint_apply_three y, fun h => ⟨(Space.slice 3 X).2, ?_⟩⟩
  apply (Space.slice 3).injective
  rw [boundaryPoint, ContinuousLinearEquiv.apply_symm_apply]
  exact Prod.ext h.symm rfl

/-- The boundary of Euclidean AdS₄ has zero volume in four-dimensional Euclidean space. -/
lemma volume_range_boundaryPoint : volume (range boundaryPoint) = 0 := by
  have h : range boundaryPoint = ((ℝ ∙ (Space.basis (3 : Fin 4)))ᗮ : Set (Space 4)) := by
    ext X
    rw [mem_range_boundaryPoint_iff, SetLike.mem_coe,
      Submodule.mem_orthogonal_singleton_iff_inner_right, Space.basis_inner]
  rw [h]
  refine Measure.addHaar_submodule volume _ fun htop => ?_
  have hm : Space.basis 3 ∈ (ℝ ∙ (Space.basis (3 : Fin 4)))ᗮ := htop ▸ Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Space.basis_inner,
    Space.basis_self] at hm
  exact one_ne_zero hm

end EuclideanAdS
