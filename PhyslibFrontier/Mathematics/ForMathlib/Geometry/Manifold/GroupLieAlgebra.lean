/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Geometry.Manifold.GroupLieAlgebra
/-!

# Left-invariant vector fields at the identity

## i. Overview

Each element of the Lie algebra of a Lie group defines a left-invariant vector field on the group.
Mathlib defines its value at `g` by pushing the element forward along left multiplication by `g`.
This file shows that the value at the identity is the element itself.

## ii. Key results

- `mulInvariantVectorField_apply_one` : the value of a left-invariant vector field at the identity.

## iii. Table of contents

- A. The value at the identity

## iv. References

There are no references for this file.

-/

public section

open scoped Manifold

/-!

## A. The value at the identity

-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]

/-- The left-invariant vector field of an element `X` of the Lie algebra takes the value `X` at the
identity. -/
lemma mulInvariantVectorField_apply_one (X : GroupLieAlgebra I G) :
    mulInvariantVectorField X (1 : G) = X :=
  congrArg (· X) ((hasMFDerivAt_id (1 : G)).congr_of_eventuallyEq (.of_forall one_mul)).mfderiv
