/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# The compact spatial dimension

## i. Overview

The extra coordinate of a scalar field is identified modulo the circumference
of a circle of fixed positive radius.

## ii. Key results

- `KaluzaKleinCircle.period_pos` : positivity of the compactification period.

## iii. Table of contents

- A. The compact spatial dimension

## iv. References

* J. M. Overduin and P. S. Wesson, Kaluza-Klein Gravity, Section 4.2,
  equations (23) and (27) with the metric scalar set to one,
  https://arxiv.org/pdf/gr-qc/9805018#page=22. [ref: overduin_wesson_1997]

-/

@[expose] public section

noncomputable section

open Real

/-!
## A. The compact spatial dimension
-/

/-- A compact spatial dimension with circular geometry. -/
structure KaluzaKleinCircle where
  /-- The radius of the extra dimension. -/
  radius : ℝ
  /-- The radius is strictly positive. -/
  radius_pos : 0 < radius

namespace KaluzaKleinCircle

variable (K : KaluzaKleinCircle)

/-- The period of the compact spatial coordinate. -/
def period : ℝ := 2 * π * K.radius

lemma period_pos : 0 < K.period :=
  mul_pos (by positivity) K.radius_pos

instance : Fact (0 < K.period) := ⟨K.period_pos⟩

end KaluzaKleinCircle
