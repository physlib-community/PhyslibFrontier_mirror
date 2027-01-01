/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.Basic
/-!

# The defining representation of `su(n)` on Weyl fermions

## i. Overview

The largest gauge algebra that can act on `n` left-handed Weyl fermions by traceless hermitian
matrices is `su(n)` itself. It acts in its defining way, with each generator acting by its own
matrix. For three generations of Standard Model fermions plus three right-handed neutrinos,
`n = 48`. This is the algebra `su(48)` that bounds the semisimple extensions of the Standard Model
gauge algebra studied by Allanach, Gripaios and Tooby-Smith.

## ii. Key results

- `FermionRepresentation.defining` : `su(n)` acting on `n` fermions in its defining way.
- `FermionRepresentation.defining_representationMatrix` : in it, a generator acts by its own
  matrix.
- `FermionRepresentation.defining_toLieHom_injective` : it is faithful.

## iii. Table of contents

- A. The defining representation of `su(n)`

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `su(48)` is the largest algebra considered,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {n : ℕ}

/-!

## A. The defining representation of `su(n)`

-/

/-- The gauge algebra `su(n)` acting on `n` left-handed Weyl fermions in its defining way. -/
noncomputable def defining (n : ℕ) : FermionRepresentation (SULieAlgebra n ℂ) n where
  toLieHom := LieHom.id

/-- In the defining representation of `su(n)`, a generator acts by its own matrix. -/
@[simp]
lemma defining_representationMatrix (X : SULieAlgebra n ℂ) :
    (defining n).representationMatrix X = X.1 := rfl

/-- Different generators of `su(n)` act differently on `n` fermions in its defining way. -/
lemma defining_toLieHom_injective (n : ℕ) : Function.Injective (defining n).toLieHom :=
  fun _ _ h => h

end FermionRepresentation
