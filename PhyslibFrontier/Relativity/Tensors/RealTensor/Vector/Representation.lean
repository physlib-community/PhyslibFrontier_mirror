/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Representation
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
/-!

# The representation of the Lorentz group on Lorentz vectors

## i. Overview

Physlib describes the action of the Lorentz group on Lorentz vectors in two ways. One is the
linear representation `Lorentz.Vector.rep`, the form Mathlib's representation theory works with.
The other is the action `Λ • v` that comes from the tensor structure. In this module we show that
the two agree, so that results about representations built from `Lorentz.Vector.rep` can be
stated with the familiar action `Λ • v`.

## ii. Key results

- `Lorentz.Vector.rep_apply_eq_smul` : the representation acts on a Lorentz vector as the Lorentz
  transformation does.

## iii. Table of contents

- A. The representation and the action

## iv. References

* None: this module only relates two descriptions of the same action in Physlib.

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The representation and the action

-/

/-- The representation `rep` of the Lorentz group sends a Lorentz vector `v` to its Lorentz
transform `Λ • v`. -/
lemma rep_apply_eq_smul (Λ : LorentzGroup d) (v : Vector d) : rep Λ v = Λ • v := by
  ext μ
  rw [smul_eq_mulVec]
  exact congrFun (rep_apply_eq_mulVec d Λ v) μ

end Vector

end Lorentz
