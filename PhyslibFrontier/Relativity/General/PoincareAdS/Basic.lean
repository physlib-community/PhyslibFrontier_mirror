/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# Anti-de Sitter space in Poincaré coordinates

## i. Overview

Anti-de Sitter space of dimension `d + 1` and radius `L` has, in Poincaré coordinates, the line
element `ds² = (L²/z²) (dz² + η_μν dx^μ dx^ν)`. Here `z > 0` is the Poincaré coordinate. It
tends to zero at the conformal boundary. The `x^μ` are the `d` coordinates along the boundary.
The boundary metric `η_μν` is diagonal with entries `±1`. One negative entry gives the space of
the anti-de Sitter / conformal field theory correspondence. All entries `1` give Euclidean
anti-de Sitter space.

A point of the chart is a function on `Option ι`. Here `ι` is a finite set of size `d`. The label
`none` is the coordinate `z`, and `some μ` is the boundary coordinate `x^μ`.

## ii. Key results

- `PoincareAdS` : the radius and the boundary signature of anti-de Sitter space.
- `PoincareAdS.flatMetricSign` : the sign of the flat metric in each coordinate direction.

## iii. Table of contents

- A. The chart and the signature

## iv. References

* J. McGreevy, Holographic duality with a view toward many-body physics, section 2, equation (2.1),
  the anti-de Sitter metric in Poincaré coordinates,
  <https://ar5iv.labs.arxiv.org/html/0909.0518#S2>. [ref: mcgreevy2010_holographic_duality]

-/

@[expose] public section

namespace GeneralRelativity

/-!

## A. The chart and the signature

-/

/-- Anti-de Sitter space in Poincaré coordinates is determined by its radius and by the signature
of the metric along the boundary. -/
structure PoincareAdS (ι : Type*) where
  /-- The anti-de Sitter radius `L`. -/
  radius : ℝ
  /-- The anti-de Sitter radius is positive. -/
  radius_pos : 0 < radius
  /-- The sign of the boundary metric `η_μμ` in the direction `μ` along the boundary. -/
  signature : ι → ℝ
  /-- The boundary metric has entries `±1`. -/
  signature_mul_self (μ : ι) : signature μ * signature μ = 1

namespace PoincareAdS

variable {ι : Type*} (A : PoincareAdS ι)

/-- The sign `η_aa = ±1` of the flat metric in the coordinate direction `a`. It is `1` in the
direction of the Poincaré coordinate `z`, and the boundary signature in the other directions. -/
def flatMetricSign : Option ι → ℝ
  | none => 1
  | some μ => A.signature μ

@[simp]
lemma flatMetricSign_none : A.flatMetricSign none = 1 := rfl

@[simp]
lemma flatMetricSign_some (μ : ι) : A.flatMetricSign (some μ) = A.signature μ := rfl

/-- The sign of the flat metric in every coordinate direction squares to one. -/
@[simp]
lemma flatMetricSign_mul_self (a : Option ι) : A.flatMetricSign a * A.flatMetricSign a = 1 := by
  rcases a with _ | μ
  · simp
  · simpa using A.signature_mul_self μ

end PoincareAdS

end GeneralRelativity
