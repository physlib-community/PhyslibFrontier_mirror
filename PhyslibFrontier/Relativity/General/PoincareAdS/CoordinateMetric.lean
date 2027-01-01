/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Algebra.Order.Field
public import PhyslibFrontier.Relativity.General.CoordinateMetric.Basic
public import PhyslibFrontier.Relativity.General.PoincareAdS.InverseMetric
/-!

# Anti-de Sitter space as a coordinate metric

## i. Overview

The metric of anti-de Sitter space in Poincaré coordinates and its inverse are defined on the region
of the chart where the Poincaré coordinate `z` is positive. Together they form a
`GeneralRelativity.CoordinateMetric`. The general curvature of a coordinate metric then applies to
anti-de Sitter space.

The region is open. Its edge `z = 0` is the conformal boundary of anti-de Sitter space. Every point
of the conformal boundary is a limit of points of the region.

## ii. Key results

- `PoincareAdS.coordinateMetric` : anti-de Sitter space as a coordinate metric.
- `PoincareAdS.mem_closure_coordinateMetric_domain` : a point of the conformal boundary is a limit
  of points of anti-de Sitter space.

## iii. Table of contents

- A. The coordinate metric
- B. The region of the chart and the conformal boundary

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equation (2.1),
  the anti-de Sitter metric in Poincaré coordinates,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

open Filter
open scoped Topology

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The coordinate metric

-/

/-- Anti-de Sitter space in Poincaré coordinates as a coordinate metric, defined where the Poincaré
coordinate `z` is positive. -/
noncomputable def coordinateMetric : CoordinateMetric (Option ι) where
  domain := {p | 0 < p none}
  components := A.metric
  inverse := A.inverseMetric
  components_comm := fun {p} _ a b => A.metric_comm p a b
  sum_inverse_mul_components := fun {p} (hp : 0 < p none) a c =>
    A.sum_inverseMetric_mul_metric hp.ne' a c

@[simp]
lemma mem_coordinateMetric_domain {p : Option ι → ℝ} :
    p ∈ A.coordinateMetric.domain ↔ 0 < p none := Iff.rfl

@[simp]
lemma coordinateMetric_components : A.coordinateMetric.components = A.metric := rfl

@[simp]
lemma coordinateMetric_inverse : A.coordinateMetric.inverse = A.inverseMetric := rfl

/-!

## B. The region of the chart and the conformal boundary

-/

/-- The region of the chart on which the anti-de Sitter metric is defined is open. -/
lemma isOpen_coordinateMetric_domain : IsOpen A.coordinateMetric.domain :=
  isOpen_lt continuous_const (continuous_apply none)

/-- A point of the conformal boundary of anti-de Sitter space, where the Poincaré coordinate `z`
vanishes, is a limit of points of the region on which the metric is defined. -/
lemma mem_closure_coordinateMetric_domain {p : Option ι → ℝ} (hp : p none = 0) :
    p ∈ closure A.coordinateMetric.domain := by
  have h : Tendsto (fun z : ℝ => Function.update p none z) (𝓝[>] 0) (𝓝 p) := by
    have hcont : Continuous fun z : ℝ => Function.update p none z :=
      continuous_const.update none continuous_id
    simpa [← hp] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto h (eventually_mem_nhdsWithin.mono fun z hz => by simpa using hz)

end PoincareAdS

end GeneralRelativity
