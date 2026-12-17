/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
/-!

# The representation of a gauge algebra on Weyl fermions

## i. Overview

In a four-dimensional gauge theory, every fermion can be written as a left-handed Weyl fermion,
by taking the charge conjugate of each right-handed one. The gauge algebra `L` then acts on the
`n` left-handed Weyl fermions by a representation on `ℂⁿ`. Each gauge generator `a` acts by a
hermitian `n × n` matrix `T_a`, its representation matrix.

Here the representation matrices are also taken to be traceless, so the representation is a
Lie algebra map into `su(n)`, in Physlib's hermitian presentation `SULieAlgebra`. This holds
automatically for a semisimple gauge algebra. For a `u(1)` acting by charges, it says the charges
sum to zero.

For three generations of Standard Model fermions plus three right-handed neutrinos, `n = 48`.
A representation on these 48 fermions is the map `β` of Allanach, Gripaios and Tooby-Smith.

## ii. Key results

- `FermionRepresentation` : a gauge algebra acting on `n` left-handed Weyl fermions.
- `FermionRepresentation.representationMatrix` : the matrix `T_a` by which a generator acts.

## iii. Table of contents

- A. Representations of a gauge algebra on fermions

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the map `β` into `su(48)` is introduced,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

/-!

## A. Representations of a gauge algebra on fermions

-/

/-- A gauge algebra `L` acting on `n` left-handed Weyl fermions. Each gauge generator acts by a
  traceless hermitian matrix, so the action is a Lie algebra map into `su(n)`. -/
structure FermionRepresentation (L : Type*) [LieRing L] [LieAlgebra ℝ L] (n : ℕ) where
  /-- The Lie algebra map sending each gauge generator to its action on the fermions. -/
  toLieHom : L →ₗ⁅ℝ⁆ SULieAlgebra n ℂ

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-- The traceless hermitian matrix `T_a` by which the gauge generator `a` acts on the fermions. -/
def representationMatrix (R : FermionRepresentation L n) (a : L) : Matrix (Fin n) (Fin n) ℂ :=
  (R.toLieHom a).1

end FermionRepresentation
