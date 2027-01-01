/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
/-!

# A metric in a coordinate chart

## i. Overview

In a coordinate chart, a metric is given by its components `g_ab` at each point. Its inverse is
given by the components `g^ab`. A metric is usually defined only on part of the chart, for example
where a coordinate is positive.

The chart is `ι → ℝ` for a finite set `ι` of coordinate labels.

## ii. Key results

- `GeneralRelativity.CoordinateMetric` : the components of a metric and of its inverse on a region
  of the chart.

## iii. Table of contents

- A. The coordinate metric

## iv. References

* None.

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The coordinate metric

-/

/-- A metric on a region of the chart `ι → ℝ`, given by its components `g_ab` and the components
`g^ab` of its inverse. -/
structure CoordinateMetric (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The region of the chart on which the metric is defined. -/
  domain : Set (ι → ℝ)
  /-- The components `g_ab` of the metric at each point. -/
  components : (ι → ℝ) → ι → ι → ℝ
  /-- The components `g^ab` of the inverse of the metric at each point. -/
  inverse : (ι → ℝ) → ι → ι → ℝ
  /-- On the region, the metric is symmetric. -/
  components_comm {p : ι → ℝ} (hp : p ∈ domain) (a b : ι) : components p a b = components p b a
  /-- On the region, the inverse metric times the metric is the identity. -/
  sum_inverse_mul_components {p : ι → ℝ} (hp : p ∈ domain) (a c : ι) :
    ∑ b, inverse p a b * components p b c = if a = c then 1 else 0

end GeneralRelativity
