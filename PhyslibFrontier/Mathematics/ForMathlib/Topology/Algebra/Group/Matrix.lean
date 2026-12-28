/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import Mathlib.Topology.Bases
/-!

# First countability of matrices and of the special linear group

## i. Overview

A matrix with countably many rows and columns is a function of countably many entries. A countable
product of first-countable spaces is first countable. So when the entries lie in a first-countable
space, the matrices form a first-countable space too. The special
linear group carries the subspace topology of the matrices, so it is first countable as well. In a
first-countable space, limits at a point can be computed along sequences. This is what the
dominated convergence theorem needs for a limit at a matrix.

## ii. Key results

- `Matrix.instFirstCountableTopology` : matrices with countably many rows and columns and entries
  in a first-countable space form a first-countable space.
- `Matrix.SpecialLinearGroup.instFirstCountableTopology` : the special linear group over a
  first-countable commutative ring is first countable.

## iii. Table of contents

- A. First countability

## iv. References

* Wikipedia, First-countable space, section Properties, subspaces and countable products of
  first-countable spaces are first countable.
  <https://en.wikipedia.org/wiki/First-countable_space#Properties>.
  [ref: wikipedia_first_countable_space]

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

end Matrix
