/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import PhyslibFrontier.SpaceAndTime.Space.FreeEvolution
/-!

# The KMS condition on Weyl operators

## i. Overview

Take `n` harmonic oscillators with frequencies `ε_i`, in units with `ħ = 1`. The free evolution
turns the Weyl operator `W(y)` into `W(y_t)`, where `y_t` is `Space.freeEvolution ε t y`.

Thermal equilibrium at inverse temperature `β` is expressed by the KMS condition. It asks for a
bounded analytic continuation of each correlation `⟨Ω, W(x) W(y_t) Ω⟩` in the time `t` to the strip
between the imaginary times `0` and `β`. On the far edge of the strip the continuation must give the
correlation in the opposite order. Here the condition is stated for Weyl operators. It is not
extended to the C⋆-algebra that they generate.

## ii. Key results

- `WeylSystem.IsKMSOnWeylOperators` : the KMS condition on Weyl operators.

## iii. Table of contents

- A. The KMS condition

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, part (12) (the vacuum of the Araki–Woods representation is a
  KMS vector for the density `γ = e^{-βh}`),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex
open scoped InnerProductSpace

variable {n : ℕ}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. The KMS condition

-/

/-- The KMS condition at inverse temperature `β` on the Weyl operators, for the state `Ω` and the
free evolution of oscillators with frequencies `ε_i`. For all phase-space vectors `x` and `y`, the
correlation of `W(x)` with `W(y)` evolved for the time `t` extends to a bounded continuous function
on the strip of complex times between the imaginary parts `0` and `β`, analytic inside it. On the
far edge, at the time `t + iβ`, this function gives the correlation in the opposite order. -/
def IsKMSOnWeylOperators (W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)) (Ω : H)
    (ε : Fin n → ℝ) (β : ℝ) : Prop :=
  ∀ x y, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (im ⁻¹' Set.uIoo 0 β) ∧
    ContinuousOn F (im ⁻¹' Set.uIcc 0 β) ∧ Bornology.IsBounded (F '' (im ⁻¹' Set.uIcc 0 β)) ∧
    (∀ t : ℝ, F t = ⟪Ω, (W x * W (Space.freeEvolution ε t y)) Ω⟫_ℂ) ∧
    ∀ t : ℝ, F (t + I * β) = ⟪Ω, (W (Space.freeEvolution ε t y) * W x) Ω⟫_ℂ

end WeylSystem

end QuantumMechanics
