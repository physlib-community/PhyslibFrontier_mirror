/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Trace
/-!

# The trace of a relabelled matrix

## i. Overview

Relabelling the rows and the columns of a square matrix by the same bijection, with
`Matrix.reindex e e`, does not change its trace: the diagonal entries are only permuted. Mathlib
has the corresponding statement for the determinant, `Matrix.det_reindex_self`, but not for the
trace.

## ii. Key results

- `Matrix.trace_reindex` : `Matrix.reindex e e` preserves the trace.

## iii. Table of contents

- A. The trace of a relabelled matrix

## iv. References

* None.

-/

@[expose] public section

namespace Matrix

variable {m n R : Type*} [Fintype m] [Fintype n] [AddCommMonoid R]

/-!

## A. The trace of a relabelled matrix

-/

/-- Relabelling the rows and columns of a square matrix by the same bijection does not change its
  trace. -/
lemma trace_reindex (e : m ≃ n) (M : Matrix m m R) : (reindex e e M).trace = M.trace :=
  Equiv.sum_comp e.symm fun i => M i i

end Matrix
