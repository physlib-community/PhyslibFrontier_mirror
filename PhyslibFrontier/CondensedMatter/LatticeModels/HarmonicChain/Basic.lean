/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
/-!

# Chain parameters of the monatomic harmonic chain

## i. Overview

A one-dimensional harmonic chain is a row of identical masses joined by nearest-neighbour springs.
The mass, spring constant and equilibrium spacing fix every normal mode of the chain.

## ii. Key results

- `HarmonicChain` : the mass, spring constant and spacing of a harmonic chain.

## iii. Table of contents

- A. Chain parameters

## iv. References

* David Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter

/-!

## A. Chain parameters

-/

/-- A one-dimensional harmonic chain of identical masses at a uniform equilibrium spacing. -/
structure HarmonicChain where
  /-- Mass of each atom. -/
  mass : ℝ
  /-- Spring constant of each nearest-neighbour bond. -/
  springConstant : ℝ
  /-- Equilibrium distance between neighbouring atoms. -/
  spacing : ℝ
  /-- The mass is positive. -/
  mass_pos : 0 < mass
  /-- The spring constant is positive. -/
  springConstant_pos : 0 < springConstant
  /-- The equilibrium spacing is positive. -/
  spacing_pos : 0 < spacing

end Physlib.CondensedMatter
