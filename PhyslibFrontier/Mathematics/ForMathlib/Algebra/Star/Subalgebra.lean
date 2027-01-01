/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Star.Subalgebra

/-!
# Centralizers of ⋆-subalgebras

## i. Overview

Mathlib's `StarSubalgebra.centralizer` is the centralizer of the star-closure of a set. For a
⋆-subalgebra, which is closed under the star, it is the ordinary centralizer of the underlying set.
Here an element commuting with every element of a ⋆-subalgebra is shown to lie in the
⋆-subalgebra centralizer, and every element of the ⋆-subalgebra commutes with the elements there.

## ii. Key results

- `StarSubalgebra.mem_centralizer_of_mem_centralizer_coe` : the ordinary centralizer of a
  ⋆-subalgebra lies in its ⋆-subalgebra centralizer.
- `StarSubalgebra.commute_of_mem_centralizer_coe` : the elements of the ⋆-subalgebra centralizer
  commute with the elements of the ⋆-subalgebra.

## iii. Table of contents

- A. The centralizer of a ⋆-subalgebra

## iv. References

* None. The statements are elementary consequences of Mathlib's definition of
  `StarSubalgebra.centralizer`.
-/

@[expose] public section

namespace StarSubalgebra

variable {R A : Type*} [CommSemiring R] [StarRing R] [Semiring A] [StarRing A] [Algebra R A]
  [StarModule R A] {S : StarSubalgebra R A} {z : A}

/-! ## A. The centralizer of a ⋆-subalgebra -/

/-- An element commuting with every element of a ⋆-subalgebra lies in the ⋆-subalgebra centralizer
of it. -/
lemma mem_centralizer_of_mem_centralizer_coe (hz : z ∈ Set.centralizer (S : Set A)) :
    z ∈ centralizer R (S : Set A) :=
  (mem_centralizer_iff R).mpr fun g hg => ⟨hz g hg, hz _ (star_mem hg)⟩

/-- Every element of a ⋆-subalgebra commutes with the elements of the ⋆-subalgebra centralizer of
it. -/
lemma commute_of_mem_centralizer_coe (hz : z ∈ centralizer R (S : Set A)) {g : A} (hg : g ∈ S) :
    Commute g z :=
  ((mem_centralizer_iff R).mp hz g hg).1

end StarSubalgebra
