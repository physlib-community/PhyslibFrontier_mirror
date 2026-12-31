/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PairAction.SymmetryGroup
/-!

# Transforming external scattering states

## i. Overview

Kets transform by the one-particle map and bras by its dual inverse.

## ii. Key results

- `PairChannel.transform_outgoing` : invariance of outgoing overlaps.
- `PairChannel.matrixElement_eq_of_mem_symmetryGroup` : invariance of matrix elements.

## iii. Table of contents

- A. External states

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

## A. External states

-/

variable {H : Type*}
variable? [AlgebraicOneParticleSpace H] => [AddCommGroup H] [Module ℂ H]
variable (U : H ≃ₗ[ℂ] H)

variable (S : Module.End ℂ (H ⊗[ℂ] H))
variable {V : Type*} (C : PairChannel V H)

/-- The channel in which the one-particle map acts on kets and its dual inverse acts on bras. -/
def transform : PairChannel V H where
  ket p := U (C.ket p)
  bra s := (C.bra s).comp U.symm.toLinearMap

lemma transform_ket (a : V) : (C.transform U).ket a = U (C.ket a) := rfl

lemma transform_bra_apply (a : V) (v : H) :
    (C.transform U).bra a v = C.bra a (U.symm v) := rfl

lemma transform_incoming (p r : V) :
    (C.transform U).incoming p r = pairAction U (C.incoming p r) := rfl

/-- The outgoing overlap is unchanged when the outgoing bras and the two-particle state
are transformed together. -/
lemma transform_outgoing (s t : V) (w : H ⊗[ℂ] H) :
    (C.transform U).outgoing s t (pairAction U w) = C.outgoing s t w := by
  induction w using TensorProduct.inductionOn with
  | tmul u v => simp [outgoing_tmul, transform]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- A scattering symmetry preserves matrix elements under simultaneous transformation
of all external states. -/
lemma matrixElement_eq_of_mem_symmetryGroup (h : U ∈ symmetryGroup S) (p r s t : V) :
    (C.transform U).matrixElement S p r s t = C.matrixElement S p r s t := by
  rw [matrixElement, transform_incoming, (mem_symmetryGroup_iff U S).mp h,
    transform_outgoing, matrixElement]

end PairChannel
