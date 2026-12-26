/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalMechanics.GoldstoneModes.Basic
public import PhyslibFrontier.ClassicalMechanics.InfinitesimalSymmetry.GoldstoneTheorem
/-!

# Goldstone modes are massless

## i. Overview

Suppose every generator `ρ X` of a symmetry with Lie algebra `𝔤` is an infinitesimal symmetry of
a potential `V`. Let `φ₀` be an equilibrium where `V` is twice continuously differentiable. By
Goldstone's theorem every Goldstone mode is then massless. So the mass matrix `M` of `V` at `φ₀`
has at least as many independent zero modes as there are independent Goldstone modes. With `𝔥`
the unbroken generators, there are `dim 𝔤 - dim 𝔥` independent Goldstone modes
(`GoldstoneModes/Basic.lean`). Hence `dim 𝔤 - dim 𝔥 ≤ dim (ker M)`.

## ii. Key results

- `ClassicalMechanics.goldstoneModes_le_ker_massMatrix` : every Goldstone mode is massless.
- `ClassicalMechanics.finrank_goldstoneModes_le_finrank_ker_massMatrix` : the mass matrix has at
  least as many independent zero modes as there are independent Goldstone modes.

## iii. Table of contents

- A. Goldstone modes are massless

## iv. References

* M. E. Peskin and D. V. Schroeder, An Introduction to Quantum Field Theory, Section 11.1
  (every generator that does not leave the minimum unchanged gives a zero eigenvalue of the mass
  matrix). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace ClassicalMechanics

open Module

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {V : E → ℝ} {φ₀ : E}
variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] {ρ : 𝔤 →ₗ[ℝ] E →L[ℝ] E}

/-!

## A. Goldstone modes are massless

-/

/-- At an equilibrium of a potential that is twice continuously differentiable there, every
Goldstone mode is massless when all generators are infinitesimal symmetries. -/
lemma goldstoneModes_le_ker_massMatrix (hρ : ∀ X, IsInfinitesimalSymmetry V (ρ X))
    (hV : ContDiffAt ℝ 2 V φ₀) (hφ₀ : fderiv ℝ V φ₀ = 0) :
    goldstoneModes ρ φ₀ ≤ LinearMap.ker (massMatrix V φ₀ : E →ₗ[ℝ] E) := by
  rintro _ ⟨X, rfl⟩
  exact (hρ X).goldstone_theorem hV hφ₀

/-- At an equilibrium of a potential that is twice continuously differentiable there, the mass
matrix has at least as many independent zero modes as there are independent Goldstone modes when
all generators are infinitesimal symmetries. -/
lemma finrank_goldstoneModes_le_finrank_ker_massMatrix [FiniteDimensional ℝ E]
    (hρ : ∀ X, IsInfinitesimalSymmetry V (ρ X)) (hV : ContDiffAt ℝ 2 V φ₀)
    (hφ₀ : fderiv ℝ V φ₀ = 0) :
    finrank ℝ (goldstoneModes ρ φ₀) ≤
      finrank ℝ (LinearMap.ker (massMatrix V φ₀ : E →ₗ[ℝ] E)) :=
  Submodule.finrank_mono (goldstoneModes_le_ker_massMatrix hρ hV hφ₀)

end ClassicalMechanics
