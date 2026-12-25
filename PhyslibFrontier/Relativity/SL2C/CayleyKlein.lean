/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SL2C.CayleyKlein
/-!

# Cayley–Klein elements as spin rotations

## i. Overview

Physlib's `Lorentz.SL2C.cayleyKlein a b h` is the `SL(2, ℂ)` matrix
`!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a]`, with `starRingEnd ℂ` complex conjugation. Here
`h` says that `normSq a + normSq b = 1`. Its Lorentz transformation is a rotation, and every
rotation arises this way. These matrices are the spin rotations, the
elements of `SU(2)`, the double cover of the rotation group. Physlib proves that they are unitary.
Here we record that they lie in `SU(2)`. We also record their matrix, so that proofs need not
unfold the definition.

Two of them are used for spin one-half. `cayleyKlein I 0` is `!![I, 0; 0, -I]`, a lift of the
rotation by `π` about the z axis. `cayleyKlein 0 (-1)` is `!![0, 1; -1, 0]`, a lift of the
rotation by `π` about the y axis. Physlib's `cayleyKleinRotation_inr_inr` gives the spatial
rotation matrices `diag(-1, -1, 1)` and `diag(-1, 1, -1)` of the two.

## ii. Key results

- `Lorentz.SL2C.coe_cayleyKlein` : the matrix of a Cayley–Klein element.
- `Lorentz.SL2C.cayleyKlein_mem_specialUnitaryGroup` : a Cayley–Klein element lies in `SU(2)`.

## iii. Table of contents

- A. Cayley–Klein elements in `SU(2)`

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups Complex

/-!

## A. Cayley–Klein elements in `SU(2)`

-/

/-- The matrix of the Cayley–Klein element with parameters `a` and `b` is
`!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a]`, with `starRingEnd ℂ` complex conjugation. -/
lemma coe_cayleyKlein (a b : ℂ) (h : normSq a + normSq b = 1) :
    (cayleyKlein a b h).1 = !![a, -(starRingEnd ℂ b); b, starRingEnd ℂ a] := rfl

/-- The matrix of a Cayley–Klein element lies in `SU(2)`, so it is a spin rotation. -/
lemma cayleyKlein_mem_specialUnitaryGroup (a b : ℂ) (h : normSq a + normSq b = 1) :
    (cayleyKlein a b h).1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨cayleyKlein_mem_unitaryGroup a b h, (cayleyKlein a b h).2⟩

end SL2C

end Lorentz
