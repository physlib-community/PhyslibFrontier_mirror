/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
/-!

# Unbroken generators

## i. Overview

Let a symmetry act linearly on a real vector space `E` of configurations `φ`. The symmetry has a
Lie algebra `𝔤`, a real vector space. Each element `X` of `𝔤` gives a generator `ρ X`, a linear
map on `E`. The generators depend linearly on `X`. The Lie bracket of `𝔤` plays no role here.

Fix a configuration `φ₀`, typically the minimum of a potential. The generators with
`ρ X φ₀ = 0` leave `φ₀` unchanged. They are the unbroken generators, written `𝔥`. When the
generators come from a Lie group acting on `E`, they form the Lie algebra of the stabiliser `H` of
`φ₀`, the subgroup of symmetries that fix `φ₀`. Here `ρ` is any linear map, and no group is
involved. The other generators are broken by `φ₀`.

## ii. Key results

- `ClassicalMechanics.unbrokenGenerators` : the generators `X` with `ρ X φ₀ = 0`.

## iii. Table of contents

- A. Unbroken generators

## iv. References

* J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127 (1962), 965–970,
  abstract and Section II (symmetries that leave the ground state invariant and broken generators).
  <https://doi.org/10.1103/PhysRev.127.965>. [ref: goldstone_salam_weinberg_1962]
* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (the generators that leave the minimum of the potential unchanged). [ref: peskin_schroeder_qft]
* C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Section 1.5.2, items 6 and 7 (the unbroken generators, which annihilate the ground
  state, and the broken ones, which do not).
  <https://ar5iv.labs.arxiv.org/html/hep-th/9808176#Ch1.S5.SS2>. [ref: burgess_goldstone_2000]

-/

@[expose] public section

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]

/-!

## A. Unbroken generators

-/

/-- The unbroken generators at the configuration `φ₀` are the elements `X` of the Lie algebra
whose generator `ρ X` leaves `φ₀` unchanged, `ρ X φ₀ = 0`. When the generators come from a Lie
group acting on the configurations, they form the Lie algebra of the stabiliser of `φ₀`. -/
noncomputable def unbrokenGenerators (ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E) (φ₀ : E) : Submodule ℝ 𝔤 :=
  LinearMap.ker ((ContinuousLinearMap.apply ℝ E φ₀).toLinearMap ∘ₗ ρ)

@[simp]
lemma mem_unbrokenGenerators {ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E} {φ₀ : E} {X : 𝔤} :
    X ∈ unbrokenGenerators ρ φ₀ ↔ ρ X φ₀ = 0 :=
  Iff.rfl

end ClassicalMechanics
