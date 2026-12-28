/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Metrizable.Basic
/-!

# Countability and metrizability of matrices and of the special linear group

## i. Overview

A matrix with countably many rows and columns is a function of countably many entries. A countable
product of first-countable spaces is first countable. So when the entries lie in a first-countable
space, the matrices form a first-countable space too. The special
linear group carries the subspace topology of the matrices, so it is first countable as well. In a
first-countable space, limits at a point can be computed along sequences. This is what the
dominated convergence theorem needs for a limit at a matrix.

In the same way, when the entries lie in a second-countable space, so do the matrices with countably
many rows and columns. When the entries lie in a pseudometrizable space, so do the matrices with
finitely many rows and columns. Measure theory needs both properties to treat a
measurable matrix-valued function as almost everywhere strongly measurable.

## ii. Key results

- `Matrix.instFirstCountableTopology` : matrices with countably many rows and columns and entries
  in a first-countable space form a first-countable space.
- `Matrix.SpecialLinearGroup.instFirstCountableTopology` : the special linear group over a
  first-countable commutative ring is first countable.
- `Matrix.instSecondCountableTopology` : matrices with countably many rows and columns and entries
  in a second-countable space form a second-countable space.
- `Matrix.instPseudoMetrizableSpace` : matrices with finitely many rows and columns and entries
  in a pseudometrizable space form a pseudometrizable space.

## iii. Table of contents

- A. First countability
- B. Second countability and metrizability

## iv. References

* Wikipedia, First-countable space, section Properties, subspaces and countable products of
  first-countable spaces are first countable.
  <https://en.wikipedia.org/wiki/First-countable_space#Properties>.
  [ref: wikipedia_first_countable_space]
* Wikipedia, Second-countable space, section Properties, countable products of second-countable
  spaces are second countable.
  <https://en.wikipedia.org/wiki/Second-countable_space#Properties>.
  [ref: wikipedia_second_countable_space]

-/

@[expose] public section

/-!

## A. First countability

-/

namespace Matrix

/-- Matrices with countably many rows and columns, and entries in a first-countable space, form a
first-countable space. -/
instance instFirstCountableTopology {m n R : Type*} [Countable m] [Countable n]
    [TopologicalSpace R] [FirstCountableTopology R] : FirstCountableTopology (Matrix m n R) :=
  inferInstanceAs (FirstCountableTopology (m → n → R))

namespace SpecialLinearGroup

/-- The special linear group over a first-countable commutative ring is first countable. -/
instance instFirstCountableTopology {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    [TopologicalSpace R] [FirstCountableTopology R] :
    FirstCountableTopology (SpecialLinearGroup n R) :=
  TopologicalSpace.firstCountableTopology_induced _ (Matrix n n R) Subtype.val

end SpecialLinearGroup

/-!

## B. Second countability and metrizability

-/

/-- Matrices with countably many rows and columns, and entries in a second-countable space, form a
second-countable space. -/
instance instSecondCountableTopology {m n R : Type*} [Countable m] [Countable n]
    [TopologicalSpace R] [SecondCountableTopology R] : SecondCountableTopology (Matrix m n R) :=
  inferInstanceAs (SecondCountableTopology (m → n → R))

/-- Matrices with finitely many rows and columns, and entries in a pseudometrizable space, form a
pseudometrizable space. -/
instance instPseudoMetrizableSpace {m n R : Type*} [Finite m] [Finite n]
    [TopologicalSpace R] [TopologicalSpace.PseudoMetrizableSpace R] :
    TopologicalSpace.PseudoMetrizableSpace (Matrix m n R) :=
  inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (m → n → R))

end Matrix
