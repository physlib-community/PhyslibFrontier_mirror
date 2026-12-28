/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import PhyslibFrontier.Relativity.General.SchwarzschildConstants.Basic
public import Physlib.StatisticalMechanics.BoltzmannConstant
/-!

# Schwarzschild black hole thermodynamics

## i. Overview

We vary the mass of a nonrotating, uncharged black hole while keeping the physical constants
fixed in one system of units. The formulas extend to real masses for differentiation, but only
positive masses describe black holes.

## ii. Key results

- `SchwarzschildThermodynamicConstants` : the fixed constants of the Schwarzschild family.

## iii. Table of contents

- A. Physical constants

## iv. References

* Robert M. Wald, The Thermodynamics of Black Holes, equation (9) in Planck units,
  https://arxiv.org/pdf/gr-qc/9912119#page=9. [ref: wald2001_black_holes]

-/

@[expose] public section

/-!

## A. Physical constants

-/

/-- Physical constants shared by a family of Schwarzschild black holes of varying mass. -/
structure SchwarzschildThermodynamicConstants extends SchwarzschildConstants where
  /-- The reduced Planck constant. -/
  reducedPlanckConstant : ℝ
  /-- The reduced Planck constant is positive. -/
  reducedPlanckConstant_pos : 0 < reducedPlanckConstant
  /-- The Boltzmann constant. -/
  boltzmannConstant : BoltzmannConstant
