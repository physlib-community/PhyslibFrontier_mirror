/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# The real φ⁴ field with two vacua

## i. Overview

The quartic potential has two equally deep wells. We keep the coupling and
vacuum amplitude explicit.

## ii. Key results

- `ScalarField.PhiFour` specifies the two positive parameters of the theory.

## iii. Table of contents

- A. Model parameters

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [section 2.2](https://arxiv.org/pdf/2009.00355#page=5), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

/-!

## A. Model parameters

-/

/-- Parameters of a real scalar field with a symmetric quartic double well.
The coupling and vacuum amplitude remain explicit here, unlike in the rescaled model
of Lizunova and van Wezel, §2.2 [ref: lizunova_van_wezel_2020]. -/
structure ScalarField.PhiFour where
  /-- Quartic coupling. -/
  coupling : ℝ
  /-- Magnitude of the vacuum field. -/
  vacuumAmplitude : ℝ
  /-- Positive coupling makes the potential bounded below. -/
  coupling_pos : 0 < coupling
  /-- Positive amplitude separates the vacua. -/
  vacuumAmplitude_pos : 0 < vacuumAmplitude
