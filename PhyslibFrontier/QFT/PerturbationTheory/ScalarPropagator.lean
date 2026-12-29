/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# The Euclidean scalar propagator

## i. Overview

At fixed momentum a scalar line contributes the reciprocal of its denominator.
Keeping the momentum dependence implicit lets us combine lines with different masses
and momentum shifts using the same Feynman parameter formula.

## ii. Key results

- `FeynmanParametrisation.scalarPropagator` gives the factor for a single line.

## iii. Table of contents

- A. Scalar propagator at fixed momentum

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.3, equation (2.171).
  <https://arxiv.org/pdf/2201.03593#page=47>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

namespace FeynmanParametrisation

/-!

## A. Scalar propagator at fixed momentum

-/

/-- The Euclidean scalar propagator at fixed momentum with denominator `A`,
typically the squared momentum plus the squared mass. -/
def scalarPropagator (A : ℝ) : ℝ := A⁻¹

lemma scalarPropagator_eq_inv (A : ℝ) : scalarPropagator A = A⁻¹ := rfl

@[simp]
lemma scalarPropagator_one : scalarPropagator 1 = 1 := inv_one

end FeynmanParametrisation
