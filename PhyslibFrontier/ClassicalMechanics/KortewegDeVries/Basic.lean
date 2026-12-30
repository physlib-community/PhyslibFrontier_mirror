/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
/-!

# The Korteweg–de Vries equation

## i. Overview

The Korteweg–de Vries (KdV) equation models nonlinear dispersive waves in shallow water.
We use real time and position coordinates in rescaled units, with time first.
The sign of the nonlinear term is chosen so that the solitary wave is a depression.

## ii. Key results

- `ClassicalMechanics.KortewegDeVries.IsSolution` describes classical solutions.

## iii. Table of contents

- A. Classical solutions


## iv. References

* A. Torrielli, Lectures on Classical Integrability,
  [section 5, equation (5.1)](https://arxiv.org/pdf/1606.02946#page=24).
  [ref: torrielli2016integrability]

-/

@[expose] public noncomputable section

namespace ClassicalMechanics.KortewegDeVries

/-!

## A. Classical solutions

-/

/-- A classical solution of the Korteweg–de Vries equation on the whole line.
We require the time derivative and the first three spatial derivatives to exist. -/
structure IsSolution (u : ℝ → ℝ → ℝ) : Prop where
  /-- The field has a time derivative at each position. -/
  time : ∀ x, Differentiable ℝ (fun t => u t x)
  /-- Each spatial profile is differentiable. -/
  space : ∀ t, Differentiable ℝ (u t)
  /-- The spatial slope is differentiable in space. -/
  space₂ : ∀ t, Differentiable ℝ (deriv (u t))
  /-- The second spatial derivative is differentiable in space. -/
  space₃ : ∀ t, Differentiable ℝ (deriv (deriv (u t)))
  /-- Dispersion and nonlinear transport determine the time evolution. -/
  equation : ∀ t x, deriv (fun s => u s x) t + deriv (deriv (deriv (u t))) x -
    6 * u t x * deriv (u t) x = 0

end ClassicalMechanics.KortewegDeVries
