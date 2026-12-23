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
- `FermionRepresentation.representationMatrix_lie` : the matrices obey the commutation relations
  `T_{⁅a, b⁆} = i (T_a T_b - T_b T_a)`.

## iii. Table of contents

- A. Representations of a gauge algebra on fermions
- B. Properties of the representation matrices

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

/-- The element of `su(n)` by which a gauge generator acts on the fermions has as its matrix the
  representation matrix `T_a` of that generator. -/
lemma val_toLieHom (R : FermionRepresentation L n) (a : L) :
    (R.toLieHom a).1 = R.representationMatrix a := rfl

/-- The representation matrix of a generator is hermitian. -/
@[simp]
lemma star_representationMatrix (R : FermionRepresentation L n) (a : L) :
    star (R.representationMatrix a) = R.representationMatrix a :=
  (R.toLieHom a).star_val_eq

/-- The representation matrix of a generator is traceless. -/
@[simp]
lemma trace_representationMatrix (R : FermionRepresentation L n) (a : L) :
    (R.representationMatrix a).trace = 0 :=
  (R.toLieHom a).trace_val_eq_zero

/-- Two actions of a gauge algebra on the same fermions are equal when every generator acts by the
  same matrix in both. -/
@[ext]
lemma ext {R R' : FermionRepresentation L n}
    (h : ∀ a, R.representationMatrix a = R'.representationMatrix a) : R = R' := by
  cases R
  cases R'
  exact congrArg mk (LieHom.ext fun a => Subtype.ext (h a))

/-!

## B. Properties of the representation matrices

The representation matrices depend linearly on the gauge generator, and they obey the commutation
relations of the gauge algebra.

-/

/-- The zero generator acts by the zero matrix. -/
@[simp]
lemma representationMatrix_zero (R : FermionRepresentation L n) : R.representationMatrix 0 = 0 := by
  simp [representationMatrix]

/-- A sum of generators acts by the sum of their representation matrices. -/
@[simp]
lemma representationMatrix_add (R : FermionRepresentation L n) (a b : L) :
    R.representationMatrix (a + b) = R.representationMatrix a + R.representationMatrix b := by
  simp [representationMatrix]

/-- A real multiple `r a` of a generator `a` acts by `r T_a`, where `T_a` is the representation
  matrix of `a`. -/
@[simp]
lemma representationMatrix_smul (R : FermionRepresentation L n) (r : ℝ) (a : L) :
    R.representationMatrix (r • a) = r • R.representationMatrix a := by
  simp [representationMatrix]

/-- The representation matrices obey the commutation relations of the gauge algebra. In the
  hermitian presentation, the bracket `⁅a, b⁆` of two generators acts by `i (T_a T_b - T_b T_a)`,
  where `T_a` and `T_b` are the representation matrices of `a` and `b`. -/
lemma representationMatrix_lie (R : FermionRepresentation L n) (a b : L) :
    R.representationMatrix ⁅a, b⁆ = Complex.I • (R.representationMatrix a *
      R.representationMatrix b - R.representationMatrix b * R.representationMatrix a) := by
  simp [representationMatrix, LieHom.map_lie]

/-- Two commuting gauge generators act on the fermions by commuting matrices. -/
lemma commute_representationMatrix_of_lie_eq_zero (R : FermionRepresentation L n) {a b : L}
    (h : ⁅a, b⁆ = 0) : Commute (R.representationMatrix a) (R.representationMatrix b) := by
  have h' := R.representationMatrix_lie a b
  rw [h, representationMatrix_zero, eq_comm, smul_eq_zero] at h'
  exact sub_eq_zero.mp (h'.resolve_left Complex.I_ne_zero)

end FermionRepresentation
