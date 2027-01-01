/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.PoincareAdS.Metric
/-!

# The inverse metric of anti-de Sitter space

## i. Overview

In Poincaré coordinates the inverse of the metric of anti-de Sitter space has the components
`g^ab = (z²/L²) η^ab`. Here `L` is the anti-de Sitter radius, `z` is the Poincaré coordinate and
`η^ab` is the inverse of the flat metric, which is diagonal with entries `±1`.

## ii. Key results

- `PoincareAdS.inverseMetric` : the components `g^ab` of the inverse metric.
- `PoincareAdS.sum_inverseMetric_mul_metric` : the inverse metric is the inverse of the metric.

## iii. Table of contents

- A. The inverse metric

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equation (2.1),
  the anti-de Sitter metric in Poincaré coordinates,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

namespace PoincareAdS

variable {ι : Type*} [DecidableEq ι] (A : PoincareAdS ι)

/-!

## A. The inverse metric

-/

/-- The components `g^ab = (z²/L²) η^ab` of the inverse of the anti-de Sitter metric at the point
`p`. -/
noncomputable def inverseMetric (p : Option ι → ℝ) (a b : Option ι) : ℝ :=
  if a = b then A.flatMetricSign a * (p none ^ 2 / A.radius ^ 2) else 0

/-- The diagonal components of the inverse of the anti-de Sitter metric in Poincaré coordinates are
the inverse conformal factor `z²/L²` times the sign of the flat metric. -/
@[simp]
lemma inverseMetric_self (p : Option ι → ℝ) (a : Option ι) :
    A.inverseMetric p a a = A.flatMetricSign a * (p none ^ 2 / A.radius ^ 2) := by
  simp [inverseMetric]

/-- The off-diagonal components of the inverse of the anti-de Sitter metric in Poincaré coordinates
vanish. -/
@[simp]
lemma inverseMetric_of_ne (p : Option ι → ℝ) {a b : Option ι} (h : a ≠ b) :
    A.inverseMetric p a b = 0 := by
  simp [inverseMetric, h]

variable [Fintype ι] in
/-- The inverse of the anti-de Sitter metric times the metric is the identity. -/
lemma sum_inverseMetric_mul_metric {p : Option ι → ℝ} (hp : p none ≠ 0) (a c : Option ι) :
    ∑ b, A.inverseMetric p a b * A.metric p b c = if a = c then 1 else 0 := by
  have hL : A.radius ≠ 0 := A.radius_pos.ne'
  rw [Finset.sum_eq_single a]
  · by_cases hac : a = c
    · subst hac
      simp only [inverseMetric_self, metric_self, ite_true]
      calc A.flatMetricSign a * (p none ^ 2 / A.radius ^ 2) *
            (A.flatMetricSign a * (A.radius ^ 2 / p none ^ 2))
          = (A.flatMetricSign a * A.flatMetricSign a) * ((p none ^ 2 / A.radius ^ 2) *
            (A.radius ^ 2 / p none ^ 2)) := by ring
        _ = 1 := by rw [flatMetricSign_mul_self, one_mul]; field_simp
    · simp [hac]
  · intro b _ hb
    simp [A.inverseMetric_of_ne p (Ne.symm hb)]
  · simp

end PoincareAdS

end GeneralRelativity
