/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import PhyslibFrontier.QuantumMechanics.CARSystem.ExtendOfDenseRange
public import PhyslibFrontier.QuantumMechanics.CARSystem.OfOrthonormal
/-!

# Majorana fields from the fields of individual modes

## i. Overview

In practice fermionic fields are given mode by mode: one self-adjoint operator `γ_i` for each mode
`i`, with `{γ_i, γ_j} = 2 δ_ij`. A general field is then a superposition of modes,
`B(x) = ∑_i x_i γ_i`. This file shows that such a family of operators determines a system of
canonical anticommutation relations (CAR).

For a superposition of finitely many modes the relations follow by bilinearity
(`CARSystem.ofOrthonormal`). For infinitely many modes the sum has to converge. It does, because
fields depend continuously on their labels and extend from finite superpositions to their limits
(`CARSystem.extendOfDenseRange`).

## ii. Key results

- `CARSystem.ofHilbertBasis` : the CAR system with given fields `B(b_i) = γ_i` on an orthonormal
  basis `b_i` of a real Hilbert space.
- `CARSystem.ofHilbertBasis_apply` : the field of the basis vector `b_i` is `γ_i`.

## iii. Table of contents

- A. Fields on a Hilbert space of labels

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

## A. Fields on a Hilbert space of labels

-/

variable {ι : Type*} [DecidableEq ι] (γ : ι → 𝒜) (hγ : ∀ i, star (γ i) = γ i)
  (h : ∀ i j, γ i * γ j + γ j * γ i = if i = j then 2 else 0)

/-- The CAR system whose field on each vector `b_i` of an orthonormal basis is a given self-adjoint
operator `γ_i`, where `{γ_i, γ_j} = 2 δ_ij`. A general label `x = ∑_i x_i b_i` has the field
`∑_i x_i γ_i`, a limit of finite sums. -/
def ofHilbertBasis (b : HilbertBasis ι ℝ E) : CARSystem (innerₗ E) 𝒜 :=
  (ofOrthonormal γ hγ h b.orthonormal).extendOfDenseRange (linearCombination ℝ b)
    (fun _ _ => rfl) <| by
      rw [DenseRange, ← LinearMap.coe_range, range_linearCombination,
        Submodule.dense_iff_topologicalClosure_eq_top]
      exact b.dense_span

@[simp]
lemma ofHilbertBasis_apply (b : HilbertBasis ι ℝ E) (i : ι) :
    ofHilbertBasis γ hγ h b (b i) = γ i := by
  have hb : b i = linearCombination ℝ b (single i 1) := by simp
  rw [hb]
  exact (extendOfDenseRange_apply _ _ _ _ _).trans (ofOrthonormal_single γ hγ h b.orthonormal i)

end QuantumMechanics.CARSystem
