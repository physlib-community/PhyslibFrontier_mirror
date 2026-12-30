/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# Massive Euclidean scalar bubble

## i. Overview

The internal lines carry the loop momentum with and without the external momentum
added. Their positive squared masses need not be equal.

## ii. Key results

- `ScalarBubble` records the two internal squared masses and their positivity.

## iii. Table of contents

- A. Internal masses

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5, integral representations.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

namespace FeynmanParametrisation

/-!

## A. Internal masses

-/

/-- A scalar one-loop bubble with two massive internal lines. -/
structure ScalarBubble where
  /-- Squared mass of the line carrying the external momentum shift. -/
  firstMassSquared : ℝ
  /-- Squared mass of the unshifted line. -/
  secondMassSquared : ℝ
  /-- The shifted line is massive. -/
  firstMassSquared_pos : 0 < firstMassSquared
  /-- The unshifted line is massive. -/
  secondMassSquared_pos : 0 < secondMassSquared

end FeynmanParametrisation
