/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.StressEnergyTensorField.Basic
/-!

# The stress-energy of pressureless matter at rest

## i. Overview

Pressureless matter, or dust, at rest is the source of Newtonian gravity. Its only stress-energy
is its rest energy. We take the mass density to be independent of time.

## ii. Key results

- `StressEnergyTensorField.staticDust` : the source made of pressureless matter at rest.

## iii. Table of contents

- A. Pressureless matter at rest

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, near equation (6.24), a source dominated by its rest energy density.
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]

-/

@[expose] public section

namespace GeneralRelativity.StressEnergyTensorField

variable {d : ℕ}

/-!

## A. Pressureless matter at rest

-/

/-- The stress-energy of pressureless matter at rest with time-independent mass density `ρ`,
for speed of light `c`. Its only nonzero component is the energy density `ρ c²`. -/
def staticDust (c : SpeedOfLight) (ρ : Space d → ℝ) : StressEnergyTensorField d where
  val x μ ν := if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then ρ x.space * c.val ^ 2 else 0

lemma staticDust_val (c : SpeedOfLight) (ρ : Space d → ℝ) (x : SpaceTime d)
    (μ ν : Fin 1 ⊕ Fin d) :
    (staticDust c ρ).val x μ ν =
      if μ = Sum.inl 0 ∧ ν = Sum.inl 0 then ρ x.space * c.val ^ 2 else 0 := rfl

end GeneralRelativity.StressEnergyTensorField
