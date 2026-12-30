/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairChannel.Basic
/-!

# Additive two-particle charges

## i. Overview

An additive symmetry generator acts on each factor of an ordered pair.
The two contributions add even for states that are not charge eigenstates.

## ii. Key results

- `PairChannel.totalCharge` : the generator on the pair space.

## iii. Table of contents

- A. Additive generators

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

/-!

## A. Additive generators

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (Q : Module.End ℂ H)

/-- The additive action of a one-particle charge on the ordered pair space. -/
def totalCharge : Module.End ℂ (H ⊗[ℂ] H) :=
  TensorProduct.map Q LinearMap.id + TensorProduct.map LinearMap.id Q

/-- On a product state the total charge acts on each particle in turn. -/
lemma totalCharge_tmul (u v : H) :
    totalCharge Q (u ⊗ₜ[ℂ] v) = Q u ⊗ₜ[ℂ] v + u ⊗ₜ[ℂ] Q v := by
  simp [totalCharge]

end PairChannel
