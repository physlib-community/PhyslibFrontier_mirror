/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Orthochronous.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
/-!

# Orthochronous Lorentz transformations

## i. Overview

A Lorentz transformation is orthochronous when it keeps the direction of time, in Physlib
`LorentzGroup.IsOrthochronous`. Orthochronous transformations map the positive-energy mass shell to
itself. Parity, `LorentzGroup.parity`, reverses the spatial components of a four-vector and keeps
its time component. So it is orthochronous, although it is not a proper Lorentz transformation.

## ii. Key results

- `LorentzGroup.isOrthochronous_parity` : parity keeps the direction of time.

## iii. Table of contents

- A. Parity

## iv. References

* Wikipedia contributors, Parity (physics), the introduction, for parity as the flip of the sign
  of the three spatial coordinates. <https://en.wikipedia.org/wiki/Parity_(physics)>.
  [ref: wikipedia_parity_physics]

-/

@[expose] public section

namespace LorentzGroup

variable {d : ℕ}

/-!

## A. Parity

-/

/-- Parity keeps the direction of time. -/
lemma isOrthochronous_parity : IsOrthochronous (parity : LorentzGroup d) := by
  rw [IsOrthochronous, val_parity, minkowskiMatrix.inl_0_inl_0]
  exact zero_le_one

end LorentzGroup
