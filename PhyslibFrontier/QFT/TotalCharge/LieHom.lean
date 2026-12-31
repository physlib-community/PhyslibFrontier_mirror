/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TotalCharge.Basic
/-!

# Lie algebra representation on ordered pairs

## i. Overview

The additive action preserves linear combinations and commutators of one-particle
generators. This gives a representation on the two-particle space.

## ii. Key results

- `PairChannel.totalChargeLieHom` : the Lie algebra representation on pairs.

## iii. Table of contents

- A. Lie algebra representation

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

attribute [local instance 100] LieRing.ofAssociativeRing

/-!

## A. Lie algebra representation

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (Q : Module.End ℂ H)

/-- The representation of the one-particle generator algebra on ordered pairs. -/
def totalChargeLieHom : Module.End ℂ H →ₗ⁅ℂ⁆ Module.End ℂ (H ⊗[ℂ] H) where
  toFun := totalCharge
  map_add' := totalCharge_add
  map_smul' a R := totalCharge_smul R a
  map_lie' := totalCharge_lie _ _

@[simp]
lemma totalChargeLieHom_apply : totalChargeLieHom Q = totalCharge Q := rfl

end PairChannel
