/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module
public import Physlib.Relativity.SpeedOfLight
/-!

# Classical constants of Schwarzschild black holes

## i. Overview

Newton's gravitational constant and the speed of light set the length scale associated
with a given mass. We hold both fixed as the mass varies.

## ii. Key results

- `SchwarzschildConstants` : the classical constants in the Schwarzschild solution.

## iii. Table of contents

- A. Classical constants

## iv. References

* P. K. Townsend, Black Holes, mass–area relation before equation (6.86) in geometrized units,
  https://arxiv.org/pdf/gr-qc/9707012#page=117. [ref: townsend1997_black_holes]

-/

@[expose] public section

/-!

## A. Classical constants

-/

/-- Classical constants shared by Schwarzschild black holes in one system of units. -/
structure SchwarzschildConstants where
  /-- Newton's gravitational constant. -/
  gravitationalConstant : ℝ
  /-- Newton's gravitational constant is positive. -/
  gravitationalConstant_pos : 0 < gravitationalConstant
  /-- The speed of light in vacuum. -/
  speedOfLight : SpeedOfLight
