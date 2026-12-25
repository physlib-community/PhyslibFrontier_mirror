/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.Completion
public import PhyslibFrontier.QuantumMechanics.CARSystem.OfHilbertBasis
public import PhyslibFrontier.QuantumMechanics.HilbertSpaces.FermionicFockSpace.MajoranaOperator
/-!

# Representation of the CAR by Majorana operators on the fermionic Fock space

## i. Overview

The canonical anticommutation relations (CAR) `{B(x), B(y)} = 2 g(x, y) 1` are realised by bounded
operators on the fermionic Fock space. Each vector `b_i` of an orthonormal basis of the labels is a
mode, and its field is the Majorana operator `γ_i = a_i† + a_i`, which fills or empties the mode.
The field of a general label is the superposition `B(x) = ∑_i x_i γ_i`.

This is an explicit representation on a nonzero Hilbert space, so the CAR are consistent for every
real inner product space of labels, also for infinitely many modes. The space of labels need not be
complete: if it is not, we restrict the fields of its completion.

This is not the representation known as the Fock representation. Each mode has two Majorana
operators, `a_i† + a_i` and `i (a_i† - a_i)`. The Fock representation contains both and is
irreducible. Here the labels are real superpositions of the modes, so only `a_i† + a_i` occurs. The
representation is then not irreducible if there is at least one mode.

## ii. Key results

- `CARSystem.fockSpaceMajoranaRepresentation` : the fields on the Fock space whose modes are
  the vectors of an orthonormal basis.
- `CARSystem.fockSpaceMajoranaRepresentation_apply` : `B(b_i) = γ_i`.
- `CARSystem.exists_fockSpaceMajoranaRepresentation` : the CAR of every real inner product space
  have a representation on a fermionic Fock space.

## iii. Table of contents

- A. The representation by Majorana operators
- B. Existence for every space of labels

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 7.1, Theorem 7.1 (the fields `a*(w) + a(w)` on the fermionic Fock space, for
  `w` in the complex one-particle space, form the irreducible Fock representation; here `w` is a
  real superposition of the modes),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#S7.SS1.
  [ref: derezinski2006]
* A. Yu. Kitaev, Unpaired Majorana fermions in quantum wires, Phys.-Usp. 44 (2001), 131–136,
  Introduction, equations (1) and (2) (the two Majorana operators `a† + a` and
  `(a - a†) / i = i (a† - a)` of each mode),
  https://ar5iv.labs.arxiv.org/html/cond-mat/0010440#Sx1.E1. [ref: kitaev_2001]

-/

@[expose] public noncomputable section

namespace QuantumMechanics.CARSystem

open FermionicFockSpace

/-!

## A. The representation by Majorana operators

-/

variable {ι E : Type*} [LinearOrder ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The representation of the CAR by Majorana operators on the fermionic Fock space. The field of
the basis vector `b_i` is the Majorana operator `γ_i = a_i† + a_i` of the mode `i`. The order of
the modes only fixes the Jordan–Wigner signs.

This explicit representation on a nonzero Hilbert space shows that the CAR are consistent for any
number of modes and that the CAR algebra is nonzero. Irreducibility is not needed for this. The
irreducible representation usually called the Fock representation (Dereziński, Theorem 7.1) also
contains the second Majorana operator `i (a_i† - a_i)` of each mode. -/
def fockSpaceMajoranaRepresentation (b : HilbertBasis ι ℝ E) :
    CARSystem (innerₗ E) (FermionicFockSpace ι →L[ℂ] FermionicFockSpace ι) :=
  ofHilbertBasis majoranaOperator star_majoranaOperator majoranaOperator_anticommutation b

@[simp]
lemma fockSpaceMajoranaRepresentation_apply (b : HilbertBasis ι ℝ E) (i : ι) :
    fockSpaceMajoranaRepresentation b (b i) = majoranaOperator i :=
  ofHilbertBasis_apply _ _ _ b i

/-!

## B. Existence for every space of labels

-/

/-- The CAR of every real inner product space have a representation by bounded operators on a
fermionic Fock space, which is a nonzero Hilbert space. -/
lemma exists_fockSpaceMajoranaRepresentation (V : Type*) [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] :
    ∃ s : Set (UniformSpace.Completion V),
      Nonempty (CARSystem (innerₗ V) (FermionicFockSpace s →L[ℂ] FermionicFockSpace s)) := by
  obtain ⟨s, b, -⟩ := exists_hilbertBasis ℝ (UniformSpace.Completion V)
  classical
  let := linearOrderOfSTO (WellOrderingRel (α := s))
  exact ⟨s, ⟨(fockSpaceMajoranaRepresentation b).comp UniformSpace.Completion.toComplₗᵢ.toLinearMap
    fun x y => UniformSpace.Completion.inner_coe x y⟩⟩

end QuantumMechanics.CARSystem
