/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import PhyslibFrontier.Mathematics.Calculus.PartialDerivative
public import PhyslibFrontier.Relativity.General.PoincareAdS.Basic
/-!

# The metric of anti-de Sitter space

## i. Overview

In Poincaré coordinates the metric of anti-de Sitter space has the components
`g_ab = (L²/z²) η_ab`. Here `L` is the anti-de Sitter radius, `z` is the Poincaré coordinate and
`η_ab` is the flat metric, which is diagonal with entries `±1`. The components depend only on `z`.

## ii. Key results

- `PoincareAdS.metric` : the components `g_ab` of the metric.
- `PoincareAdS.partialDerivative_metric` : the coordinate derivatives of the metric.

## iii. Table of contents

- A. The metric
- B. Its coordinate derivatives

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

## A. The metric

-/

/-- The components `g_ab = (L²/z²) η_ab` of the anti-de Sitter metric in Poincaré coordinates at
the point `p`, where `η_ab` is diagonal with entries `1` along `z` and the boundary signature
along the boundary. -/
noncomputable def metric (p : Option ι → ℝ) (a b : Option ι) : ℝ :=
  if a = b then A.flatMetricSign a * (A.radius ^ 2 / p none ^ 2) else 0

/-- The diagonal components of the anti-de Sitter metric in Poincaré coordinates are the
conformal factor `L²/z²` times the sign of the flat metric. -/
@[simp]
lemma metric_self (p : Option ι → ℝ) (a : Option ι) :
    A.metric p a a = A.flatMetricSign a * (A.radius ^ 2 / p none ^ 2) := by
  simp [metric]

/-- The off-diagonal components of the anti-de Sitter metric in Poincaré coordinates vanish. -/
@[simp]
lemma metric_of_ne (p : Option ι → ℝ) {a b : Option ι} (h : a ≠ b) : A.metric p a b = 0 := by
  simp [metric, h]

/-- The anti-de Sitter metric in Poincaré coordinates is symmetric. -/
lemma metric_comm (p : Option ι → ℝ) (a b : Option ι) : A.metric p a b = A.metric p b a := by
  rcases eq_or_ne a b with rfl | h
  · rfl
  · rw [A.metric_of_ne p h, A.metric_of_ne p h.symm]

/-!

## B. Its coordinate derivatives

-/

variable [Fintype ι] in
/-- The anti-de Sitter metric in Poincaré coordinates depends only on the coordinate `z`, and its
derivative with respect to `z` is `-2/z` times the metric. -/
lemma partialDerivative_metric {p : Option ι → ℝ} (hp : 0 < p none) (a b c : Option ι) :
    partialDerivative c (fun q => A.metric q a b) p =
      if c = none ∧ a = b then A.flatMetricSign a * (-2 * A.radius ^ 2 / p none ^ 3) else 0 := by
  by_cases hab : a = b
  · subst hab
    have h : HasDerivAt (fun y : ℝ => A.radius ^ 2 / y ^ 2) (-2 * A.radius ^ 2 / p none ^ 3)
        (p none) := by
      have h := ((hasDerivAt_pow 2 (p none)).inv (pow_ne_zero 2 hp.ne')).const_mul (A.radius ^ 2)
      convert h using 1
      · ext y
        simp [div_eq_mul_inv]
      · field_simp
        ring
    rw [partialDerivative_of_eventuallyEq
      (g := fun y => A.flatMetricSign a * (A.radius ^ 2 / y ^ 2)) (Ioi_mem_nhds hp)
      (fun q _ => A.metric_self q a) (h.const_mul _) c]
    by_cases hc : c = none <;> simp [hc]
  · simp [hab]

end PoincareAdS

end GeneralRelativity
