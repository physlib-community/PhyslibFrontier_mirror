/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.HarmonicChain.Basic
/-!

# Spring force of the monatomic harmonic chain

## i. Overview

Each spring pulls its two ends together with a force proportional to its extension.
Summing the forces from the two neighbouring springs gives the net force on each atom.

## ii. Key results

- `HarmonicChain.force` : the net spring force on each atom.

## iii. Table of contents

- A. Spring force

## iv. References

* David Tong, Applications of Quantum Mechanics, section 4.1.1, pp. 103–104,
  <https://www.damtp.cam.ac.uk/user/tong/aqm/aqmfour.pdf#page=2>. [ref: tong_aqm_phonons]

-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.HarmonicChain

variable (C : HarmonicChain)

/-!

## A. Spring force

-/

/-- Net spring force on site `n` at time `t` for the displacement field `u`. -/
def force (u : ℤ → ℝ → ℝ) (n : ℤ) (t : ℝ) : ℝ :=
  C.springConstant * (u (n + 1) t + u (n - 1) t - 2 * u n t)

end Physlib.CondensedMatter.HarmonicChain
