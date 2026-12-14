/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!

# Regular Weyl systems

## i. Overview

For a Weyl system on a Hilbert space and a phase-space vector `x`, the unitary operators `W(t x)`,
`t ∈ ℝ`, form a one-parameter group. The Weyl system is regular if each of these groups is strongly
continuous, i.e. `W(t x) ψ` depends continuously on `t` for every state `ψ`. Regularity is what
allows one to recover field operators from the Weyl operators: by Stone's theorem a strongly
continuous unitary group is `W(t x) = e^{itΦ(x)}` for a self-adjoint field operator `Φ(x)`.
Representations that are not regular, such as the one on `ℓ²(V)` by translations, have no field
operators.

## ii. Key results

- `WeylSystem.IsRegular` : the condition that each one-parameter group `t ↦ W(t x)` on a Hilbert
  space is strongly continuous.

## iii. Table of contents

- A. Regularity

## iv. References

* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4. [ref: Reed1972]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Regularity

-/

/-- A Weyl system on a Hilbert space is regular if, for every phase-space vector `x` and every
state `ψ`, the vector `W(t x) ψ` depends continuously on the real parameter `t`, i.e. each
one-parameter group `t ↦ W(t x)` is strongly continuous. -/
def IsRegular (W : WeylSystem ω (H →L[ℂ] H)) : Prop :=
  ∀ (x : V) (ψ : H), Continuous fun t : ℝ => W (t • x) ψ

end WeylSystem

end QuantumMechanics
