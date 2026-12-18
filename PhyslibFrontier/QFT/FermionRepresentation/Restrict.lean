/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.CubicAnomaly
/-!

# Restricting the gauge algebra acting on Weyl fermions

## i. Overview

A gauge algebra `L` acting on `n` left-handed Weyl fermions also gives an action of each of its
subalgebras `K`, with each generator of `K` acting as it does in `L`. This is the restriction of
the representation to `K`. Examples are the Standard Model gauge algebra inside a grand unified
algebra such as `su(5)`, or one simple factor of a semisimple gauge algebra such as the `su(3)` in
`su(3) ⊕ su(2)`.

The representation matrices, and so the cubic anomaly, of the restriction are those of the whole
gauge algebra evaluated on the generators of `K`.

## ii. Key results

- `FermionRepresentation.restrict` : the restriction to a subalgebra.
- `FermionRepresentation.cubicAnomaly_restrict` : the cubic anomaly of the restriction is that of
  the whole gauge algebra.

## iii. Table of contents

- A. The restriction to a subalgebra
- B. The cubic anomaly of the restriction

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 3, where
  representations are restricted to the simple ideals of a semisimple algebra,
  https://arxiv.org/pdf/2104.14555v3#page=3 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The restriction to a subalgebra

-/

/-- The restriction of the gauge algebra's action on the fermions to a subalgebra `K`: each
  generator of `K` acts as it does in the whole gauge algebra. -/
noncomputable def restrict (R : FermionRepresentation L n) (K : LieSubalgebra ℝ L) :
    FermionRepresentation K n where
  toLieHom := R.toLieHom.comp K.incl

/-- In the restriction to a subalgebra, a generator acts by its representation matrix in the
  whole gauge algebra. -/
@[simp]
lemma representationMatrix_restrict (R : FermionRepresentation L n) (K : LieSubalgebra ℝ L)
    (a : K) : (R.restrict K).representationMatrix a = R.representationMatrix a := rfl

/-!

## B. The cubic anomaly of the restriction

-/

/-- The cubic anomaly of the restriction to a subalgebra is that of the whole gauge algebra. -/
@[simp]
lemma cubicAnomaly_restrict (R : FermionRepresentation L n) (K : LieSubalgebra ℝ L)
    (a b c : K) : (R.restrict K).cubicAnomaly a b c = R.cubicAnomaly a b c := rfl

end FermionRepresentation
