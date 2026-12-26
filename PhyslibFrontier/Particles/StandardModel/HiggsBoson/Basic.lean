/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Particles.StandardModel.HiggsBoson.Basic
/-!

# The components of the Higgs vacuum

## i. Overview

The Higgs doublet has an upper component of electric charge `1` and a neutral lower component.
Physlib's `HiggsVec.ofReal r` is the Higgs doublet `(0, √r)` with squared norm `r`. For a suitable
`r`, it is the vacuum of the Higgs potential. This file gives its two components. With them,
results on the vacuum do not depend on how `HiggsVec.ofReal` is defined.

## ii. Key results

- `HiggsVec.ofReal_apply_zero` : the charged upper component of the vacuum is zero.
- `HiggsVec.ofReal_apply_one` : the neutral lower component of the vacuum is `√r`.

## iii. Table of contents

- A. The components of the vacuum

## iv. References

* S. Weinberg, A Model of Leptons, Phys. Rev. Lett. 19 (1967), 1264–1266. The whole letter proposes
  the electroweak theory of leptons, with a scalar doublet whose vacuum expectation value lies in
  its neutral component. <https://doi.org/10.1103/PhysRevLett.19.1264>. [ref: weinberg_1967]
* A. Salam, Weak and Electromagnetic Interactions, in N. Svartholm (ed.), Elementary Particle
  Theory, Nobel Symposium 8 (1968), 367–377 (the independent proposal of the same theory).
  [ref: salam_1968]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the vacuum expectation value of the Higgs doublet).
  [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace StandardModel

namespace HiggsVec

/-!

## A. The components of the vacuum

-/

/-- The charged upper component of the vacuum `ofReal r = (0, √r)` is zero. -/
@[simp]
lemma ofReal_apply_zero (r : ℝ) : ofReal r 0 = 0 := by
  simp [ofReal]

/-- The neutral lower component of the vacuum `ofReal r = (0, √r)` is `√r`. -/
@[simp]
lemma ofReal_apply_one (r : ℝ) : ofReal r 1 = Real.sqrt r := by
  simp [ofReal]

end HiggsVec

end StandardModel
