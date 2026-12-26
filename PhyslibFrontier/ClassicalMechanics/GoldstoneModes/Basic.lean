/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import PhyslibFrontier.ClassicalMechanics.UnbrokenGenerators.Basic
/-!

# Goldstone modes

## i. Overview

Let a symmetry with Lie algebra `𝔤` act linearly on a real vector space `E` of configurations.
We write `ρ X` for the generator of an element `X` of `𝔤`. The Goldstone modes at a configuration
`φ₀` are the directions `ρ X φ₀` in which the symmetry moves `φ₀`. With `𝔥` the unbroken
generators, there are `dim 𝔤 - dim 𝔥` independent Goldstone modes.

By Goldstone's theorem, every Goldstone mode at an equilibrium of a symmetric potential is
massless (see `GoldstoneModes/Massless.lean`).

## ii. Key results

- `ClassicalMechanics.goldstoneModes` : the directions `ρ X φ₀`.
- `ClassicalMechanics.finrank_goldstoneModes_add_finrank_unbrokenGenerators` :
  `dim (Goldstone modes) + dim 𝔥 = dim 𝔤`.

## iii. Table of contents

- A. Goldstone modes
- B. The number of Goldstone modes

## iv. References

* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (every generator that does not leave the minimum unchanged gives a Goldstone mode).
  [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace ClassicalMechanics

open Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]

/-!

## A. Goldstone modes

-/

/-- The Goldstone modes at the configuration `φ₀` are the directions in which the generators of
the symmetry move `φ₀`. They are the vectors `ρ X φ₀`, where `ρ X` is the generator of the
element `X` of the Lie algebra. -/
noncomputable def goldstoneModes (ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E) (φ₀ : E) : Submodule ℝ E :=
  LinearMap.range ((ContinuousLinearMap.apply ℝ E φ₀).toLinearMap ∘ₗ ρ)

variable {ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E} {φ₀ : E}

@[simp]
lemma mem_goldstoneModes {ψ : E} : ψ ∈ goldstoneModes ρ φ₀ ↔ ∃ X, ρ X φ₀ = ψ :=
  Iff.rfl

/-!

## B. The number of Goldstone modes

-/

/-- The number of independent Goldstone modes plus the number of independent unbroken generators
is the dimension of the Lie algebra. -/
lemma finrank_goldstoneModes_add_finrank_unbrokenGenerators [FiniteDimensional ℝ 𝔤] :
    finrank ℝ (goldstoneModes ρ φ₀) + finrank ℝ (unbrokenGenerators ρ φ₀) = finrank ℝ 𝔤 :=
  LinearMap.finrank_range_add_finrank_ker _

end ClassicalMechanics
