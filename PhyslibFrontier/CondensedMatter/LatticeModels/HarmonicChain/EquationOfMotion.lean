/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.HarmonicChain.Force
public import Mathlib.Analysis.Calculus.Deriv.Basic
/-!

# Equation of motion of the monatomic harmonic chain

## i. Overview

Each atom accelerates under the net spring force.
We measure elapsed time from a fixed origin.

## ii. Key results

- `HarmonicChain.EquationOfMotion` : Newton's second law for every atom.

## iii. Table of contents

- A. Equation of motion

## iv. References

* David Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.HarmonicChain

variable (C : HarmonicChain)

/-!

## A. Equation of motion

-/

/-- Newton's second law for the displacement of every atom in the chain. -/
def EquationOfMotion (u : ℤ → ℝ → ℝ) : Prop :=
  ∀ n t, DifferentiableAt ℝ (u n) t ∧
    HasDerivAt (deriv (u n)) (C.force u n t / C.mass) t

end Physlib.CondensedMatter.HarmonicChain
