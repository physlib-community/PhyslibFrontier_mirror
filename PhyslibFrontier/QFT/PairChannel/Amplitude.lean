/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairChannel.Basic
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Basic
/-!

# Two-particle scattering amplitudes

## i. Overview

The amplitude restricts a pair operator's matrix elements to configurations
that conserve momentum. The all-incoming convention reverses the signs of
both outgoing momenta relative to the labels on the bras.

## ii. Key results

- `PairChannel.amplitude_ofIncomingOutgoing` : evaluation with physical momentum labels.

## iii. Table of contents

- A. Momentum-conserving amplitudes

## iv. References

* S. Weinberg, The Quantum Theory of Fields, Vol. I,
  [Chapter 3](https://doi.org/10.1017/CBO9781139644167.005), §3.3, S-matrix symmetries
  [ref: weinberg1995_qft1].

-/

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace PairChannel

open TwoToTwoKinematics

/-!

## A. Momentum-conserving amplitudes

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable {V : Type*} (C : PairChannel V H) (S : Module.End ℂ (H ⊗[ℂ] H))

/-- The scattering matrix element at momentum-conserving kinematics. -/
def amplitude [AddCommGroup V] (K : TwoToTwoKinematics V) : ℂ :=
  C.matrixElement S (K.momentum 0) (K.momentum 1) (-K.momentum 2) (-K.momentum 3)

lemma amplitude_ofIncomingOutgoing [AddCommGroup V] (p r s t : V) (h : p + r = s + t) :
    C.amplitude S (ofIncomingOutgoing p r s t h) = C.matrixElement S p r s t := by
  simp [amplitude]

end PairChannel
