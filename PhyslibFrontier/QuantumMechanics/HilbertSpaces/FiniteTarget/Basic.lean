/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.FiniteTarget.Basic
/-!

# Linear equivalence with Euclidean space for a finite Hilbert space

## i. Overview

Physlib's `FiniteHilbertSpace.linearEquivEuclidean` identifies the finite-dimensional Hilbert space
`𝓗[d]` with Euclidean space `EuclideanSpace ℂ d`. This file shows that the equivalence sends a
state to its vector of amplitudes. Its inverse builds the state with given amplitudes.

## ii. Key results

- `FiniteHilbertSpace.linearEquivEuclidean_apply` : the equivalence extracts the amplitude vector
  of a state.
- `FiniteHilbertSpace.linearEquivEuclidean_symm_apply_val` : the inverse equivalence builds a state
  with the given amplitude vector.

## iii. Table of contents

- A. Evaluation of the linear equivalence

## iv. References

* None.

-/

@[expose] public section

namespace QuantumMechanics

namespace FiniteHilbertSpace

variable {d : Type*} [Fintype d] [DecidableEq d]

/-!

## A. Evaluation of the linear equivalence

-/

/-- The linear equivalence to Euclidean space extracts the underlying vector of amplitudes. -/
lemma linearEquivEuclidean_apply (ψ : 𝓗[d]) :
    linearEquivEuclidean ψ = ψ.val := rfl

/-- The inverse linear equivalence from Euclidean space builds a state with those amplitudes. -/
lemma linearEquivEuclidean_symm_apply_val (v : EuclideanSpace ℂ d) :
    (linearEquivEuclidean.symm v).val = v := rfl

end FiniteHilbertSpace

end QuantumMechanics
