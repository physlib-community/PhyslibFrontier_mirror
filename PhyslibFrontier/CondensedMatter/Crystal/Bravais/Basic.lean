/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.CondensedMatter.Crystal.Bravais.Basic
/-!

# The translation vectors of a Bravais lattice

## i. Overview

A Bravais lattice of dimension `d` in space is fixed by `d` primitive vectors. Its translations
are labelled by `d` integers. The vector of a translation is the combination of the primitive
vectors with these integers as coefficients. In particular the basis translations, with one
integer equal to `1` and the others `0`, move the lattice by the primitive vectors themselves.

## ii. Key results

- `Crystal.Embedding.vector_ofVectors` : the vector of a translation is the integer combination
  of the primitive vectors.
- `Crystal.Embedding.vector_ofVectors_basisFun` : the vector of a basis translation is the
  corresponding primitive vector.

## iii. Table of contents

- A. The vector of a translation

## iv. References

* None.

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

variable {d : ℕ} {E : Type*} [NormedAddCommGroup E]

/-! ## A. The vector of a translation -/

/-- The vector of the translation `n` of the Bravais lattice with primitive vectors `v` is the
combination of the vectors `v j` with the integer coefficients `n j`. -/
lemma vector_ofVectors (v : Fin d → E) (n : Fin d → ℤ) :
    (ofVectors v).vector n = ∑ j, n j • v j := rfl

/-- The vector of the `j`-th basis translation of the Bravais lattice with primitive vectors `v`
is `v j`. -/
lemma vector_ofVectors_basisFun (v : Fin d → E) (j : Fin d) :
    (ofVectors v).vector (Pi.basisFun ℤ (Fin d) j) = v j := by
  simp [vector_ofVectors, Pi.single_apply]

end Physlib.CondensedMatter.Crystal.Embedding
