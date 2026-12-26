/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import PhyslibFrontier.QuantumMechanics.CARSystem.Basic
/-!

# Majorana fields of finite superpositions of modes

## i. Overview

In practice fermionic fields are given mode by mode: one self-adjoint operator `γ_i` for each mode
`i`, with `{γ_i, γ_j} = 2 δ_ij`. A finite superposition of modes with real coefficients `x_i` then
has the field `∑_i x_i γ_i`. By bilinearity these fields satisfy the canonical anticommutation
relations (CAR).

Infinite superpositions need a limit. They are treated in `CARSystem.ofHilbertBasis`.

## ii. Key results

- `CARSystem.ofOrthonormal` : the fields of finite superpositions of modes.
- `CARSystem.ofOrthonormal_single` : the field of a single mode is its given operator.

## iii. Table of contents

- A. Fields of finite superpositions of modes

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 4.1 (representations of the CAR over a Euclidean space),
  https://arxiv.org/pdf/math-ph/0511030#page=14. [ref: derezinski2006]
* A. Yu. Kitaev, Unpaired Majorana fermions in quantum wires, Phys.-Usp. 44 (2001), 131–136,
  equation (2) (self-adjoint Majorana operators, one for each index `i`, with
  `{γ_i, γ_j} = 2 δ_ij`). <https://ar5iv.labs.arxiv.org/html/cond-mat/0010440#Sx1.E2>.
  [ref: kitaev_2001]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open Finsupp
open scoped InnerProductSpace

variable {E 𝒜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CStarAlgebra 𝒜]

/-!

## A. Fields of finite superpositions of modes

-/

variable {ι : Type*} [DecidableEq ι] (γ : ι → 𝒜) (hγ : ∀ i, star (γ i) = γ i)
  (h : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)

/-- The fields `∑_i x_i γ_i` of finite superpositions of modes. The operators `γ_i` of the modes are
self-adjoint with `{γ_i, γ_j} = 2 δ_ij`. The label `∑_i x_i e_i` is given by its finitely many
coefficients `x_i` with respect to the orthonormal vectors `e_i`. -/
def ofOrthonormal {e : ι → E} (he : Orthonormal ℝ e) :
    CARSystem ((innerₗ E).compl₁₂ (linearCombination ℝ e) (linearCombination ℝ e)) 𝒜 where
  toLinearMap := linearCombination ℝ γ
  star_apply' f := by simp [linearCombination_apply, Finsupp.sum, hγ]
  anticommutation_relation' f g := by
    induction f using Finsupp.induction_linear with
    | zero => simp
    | add f₁ f₂ h₁ h₂ =>
      simp only [map_add, LinearMap.add_apply, Complex.ofReal_add, mul_add, add_smul, add_mul,
        ← h₁, ← h₂]
      abel
    | single i r =>
      induction g using Finsupp.induction_linear with
      | zero => simp
      | add g₁ g₂ h₁ h₂ =>
        simp only [map_add, Complex.ofReal_add, mul_add, add_smul, add_mul, ← h₁, ← h₂]
        abel
      | single j s =>
        have hγγ := congrArg ((r * s) • ·) (h i j)
        simp only [smul_add] at hγγ
        rw [LinearMap.compl₁₂_apply, innerₗ_apply_apply]
        simp only [linearCombination_single, smul_mul_smul_comm, mul_comm s r, hγγ,
          real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.1 he]
        split_ifs
        · rw [← Complex.coe_smul, ← one_add_one_eq_two, smul_add, ← two_smul ℂ, smul_smul]
          simp [mul_comm]
        · simp

/-- The field of the single mode `i` is the given operator `γ_i`. -/
@[simp]
lemma ofOrthonormal_single {e : ι → E} (he : Orthonormal ℝ e) (i : ι) :
    ofOrthonormal γ hγ h he (single i 1) = γ i := by
  simp [ofOrthonormal]

end QuantumMechanics.CARSystem
