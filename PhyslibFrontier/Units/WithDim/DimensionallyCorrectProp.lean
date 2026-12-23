/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Physlib.Units.Basic
public import Physlib.Units.WithDim.Basic
public import PhyslibFrontier.Units.Basic

/-!
# Units tactics for dimensionful propositions

A tactic for proving the dimensional correctness of relations between `WithDim` quantities.

## i. Overview

The tactic `dimensionally_correct_prop` closes a proof of `IsDimensionallyCorrect` for a
proposition on `WithDim` quantities. It takes a lemma stating the proposition as an `↔`. It
rewrites with this lemma after changing units. It then checks that the two sides still agree. If
it fails, check that the proposition is given through its equivalence lemma, that every quantity
has the right `WithDim` dimension, and that all denominators have nonzero scale factors.

## ii. Key results

- `dimensionally_correct_prop` : close a dimensional-correctness proof for a proposition on
  `WithDim` quantities, given the lemma stating the proposition as an equivalence.

## iii. Table of contents

- A. The dimensional-correctness tactic

## iv. References

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

/-!

## A. The dimensional-correctness tactic

-/

/-- Close a dimensional-correctness proof for a proposition on `WithDim` quantities, using a
  lemma `h : Formula ... ↔ ...` that states the proposition as an equivalence. -/
macro "dimensionally_correct_prop" h:ident : tactic =>
  `(tactic| (
    rw [isDimensionallyCorrect_iff]
    intro u1 u2
    funext
    simp only [UnitDependent.scaleUnit_apply_fun, UnitDependent.scaleUnit_apply_fun_left]
    have hiff := $h
    simp only [hiff]
    simp only [WithDim.scaleUnit_val, NNReal.smul_def, smul_eq_mul]
    simp only [map_mul, map_inv, NNReal.coe_mul, NNReal.coe_inv]
    apply propext
    constructor <;> intro h' <;>
      field_simp [LTMCTUnitChoices.coe_dimScale_ne_zero] at h' ⊢ <;>
      ring_nf at h' ⊢ <;> linarith))
