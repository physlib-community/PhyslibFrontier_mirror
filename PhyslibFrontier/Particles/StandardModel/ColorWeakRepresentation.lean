/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.TensorProduct
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# The color and weak action on one generation of fermions

## i. Overview

One generation of Standard Model fermions is made of `15` left-handed Weyl fermions, with each
right-handed fermion replaced by its left-handed charge conjugate. Under the color and weak
factors `su(3) ⊕ su(2)` they form five multiplets, numbered in this order:

- the quark doublet `Q` in the `(3, 2)`, six fermions;
- the up antiquark `u^c` in the `(3̄, 1)`, three fermions;
- the down antiquark `d^c` in the `(3̄, 1)`, three fermions;
- the lepton doublet `L` in the `(1, 2)`, two fermions;
- the positron `e^c` in the `(1, 1)`, one fermion.

Hypercharge, which also tells `u^c` from `d^c`, is added in `StandardModel.oneGeneration`.

## ii. Key results

- `StandardModel.colorWeakRepresentation` : `su(3) ⊕ su(2)` acting on one generation.

## iii. Table of contents

- A. The color and weak action

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4, Table 1 (the
  representations of the fermions of one generation),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]

-/

@[expose] public section

namespace StandardModel

open FermionRepresentation

/-!

## A. The color and weak action

-/

/-- The color and weak factors `su(3) ⊕ su(2)` acting on one generation of Standard Model fermions,
  `(3, 2) ⊕ (3̄, 1) ⊕ (3̄, 1) ⊕ (1, 2) ⊕ (1, 1)`: the quark doublet, the up and down antiquarks, the
  lepton doublet and the positron. This is the Standard Model action on one generation without
  hypercharge. It is kept separate so that `StandardModel.oneGeneration` can add the hypercharge
  action to it. The up and down antiquarks transform in the same way here; only hypercharge tells
  them apart. -/
noncomputable def colorWeakRepresentation :
    FermionRepresentation (SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ) 15 :=
  ((defining 3).tensorProduct (defining 2)).directSum
    (((defining 3).conjugate.tensorProduct (trivial _ 1)).directSum
      (((defining 3).conjugate.tensorProduct (trivial _ 1)).directSum
        (((trivial _ 1).tensorProduct (defining 2)).directSum (trivial _ 1))))

end StandardModel
