/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
/-!

# Travelling waves on the line

## i. Overview

A travelling wave carries its initial profile at constant velocity without changing shape.
Time and position are real coordinates, with time first.

## ii. Key results

- `ClassicalMechanics.deriv_travellingWave` shows that the slope travels with the wave.

## iii. Table of contents

- A. Travelling waves

## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5, equation (5.2)](https://arxiv.org/pdf/1606.02946#page=24).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics

/-!

## A. Travelling waves

-/

/-- A profile `f` translating at constant velocity `v`. -/
def travellingWave (f : ℝ → ℝ) (v t x : ℝ) : ℝ := f (x - v * t)

variable {f : ℝ → ℝ} (v : ℝ)

lemma travellingWave_apply (f : ℝ → ℝ) (t x : ℝ) :
    travellingWave f v t x = f (x - v * t) := rfl

@[simp]
lemma travellingWave_zero (f : ℝ → ℝ) : travellingWave f v 0 = f := by
  funext x
  simp [travellingWave_apply]

lemma hasDerivAt_travellingWave_time (hf : Differentiable ℝ f) (t x : ℝ) :
    HasDerivAt (fun s => travellingWave f v s x) (deriv f (x - v * t) * -v) t := by
  simpa [travellingWave_apply, Function.comp_def] using
    (hf (x - v * t)).hasDerivAt.comp t (((hasDerivAt_id' t).const_mul v).const_sub x)

lemma hasDerivAt_travellingWave_space (hf : Differentiable ℝ f) (t x : ℝ) :
    HasDerivAt (travellingWave f v t) (deriv f (x - v * t)) x := by
  simpa [Function.comp_def] using!
    (hf (x - v * t)).hasDerivAt.comp x ((hasDerivAt_id' x).sub_const (v * t))

/-- The spatial slope of a travelling wave travels at the same velocity as the wave. -/
lemma deriv_travellingWave (hf : Differentiable ℝ f) (t : ℝ) :
    deriv (travellingWave f v t) = travellingWave (deriv f) v t :=
  funext fun x => (hasDerivAt_travellingWave_space v hf t x).deriv

end ClassicalMechanics
