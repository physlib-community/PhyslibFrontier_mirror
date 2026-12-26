/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.Basic
/-!

# Unitary changes of fermion basis

## i. Overview

The kinetic terms of `n` left-handed Weyl fermions do not change when the fields are mixed by a
unitary matrix `U`, `ψ ↦ U ψ`. A gauge generator acting by `T_a` then acts by `U T_a U†`. This is
the conjugation `SULieAlgebra.conj U` of `su(n)` by the unitary matrix `U`.

Changing the phases of some of the fields is the case where `U` is diagonal. For example, the `10`
of `su(5)` contains the up antiquarks in the `3̄` of colour only up to the sign of one of them.

## ii. Key results

- `FermionRepresentation.changeBasis` : a representation in a new fermion basis.
- `FermionRepresentation.representationMatrix_changeBasis_apply_of_eq_diagonal` : the entries
  when the phases of the fermions change.

## iii. Table of contents

- A. The change of basis

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  a linear change of variables of the fermion fields gives an equivalent theory,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

open Matrix

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The change of basis

-/

/-- The representation `R` of a gauge algebra on `n` Weyl fermions, written in the fermion basis
  obtained with the unitary matrix `U`. Each generator acts by its matrix in `R` conjugated by
  `U`, as given by `SULieAlgebra.conj U`. -/
noncomputable def changeBasis (R : FermionRepresentation L n) (U : unitaryGroup (Fin n) ℂ) :
    FermionRepresentation L n where
  toLieHom :=
    { toLinearMap := SULieAlgebra.conj U ∘ₗ R.toLieHom.toLinearMap
      map_lie' {a b} := by simp [SULieAlgebra.conj_lie] }

/-- In the fermion basis obtained with the unitary matrix `U`, a generator acts by the conjugate
  by `U` of the element of `su(n)` by which it acts in the old basis. -/
@[simp]
lemma toLieHom_changeBasis_apply (R : FermionRepresentation L n) (U : unitaryGroup (Fin n) ℂ)
    (a : L) : (R.changeBasis U).toLieHom a = SULieAlgebra.conj U (R.toLieHom a) :=
  rfl

/-- In the fermion basis obtained with the unitary matrix `U`, a generator `a` acts by
  `U T_a U†`, where `T_a` is its representation matrix in the old basis. -/
lemma representationMatrix_changeBasis (R : FermionRepresentation L n)
    (U : unitaryGroup (Fin n) ℂ) (a : L) :
    (R.changeBasis U).representationMatrix a = U.1 * R.representationMatrix a * star U.1 :=
  rfl

/-- When each fermion `ψ_i` is multiplied by a phase `d i`, the entry of a representation matrix
  between the fermions `i` and `j` is multiplied by `d i` and by the complex conjugate of `d j`. -/
lemma representationMatrix_changeBasis_apply_of_eq_diagonal (R : FermionRepresentation L n)
    {U : unitaryGroup (Fin n) ℂ} {d : Fin n → ℂ} (hU : U.1 = diagonal d) (a : L) (i j : Fin n) :
    (R.changeBasis U).representationMatrix a i j =
      d i * R.representationMatrix a i j * star (d j) := by
  rw [representationMatrix_changeBasis, hU, star_eq_conjTranspose, diagonal_conjTranspose,
    mul_diagonal, diagonal_mul]
  rfl

end FermionRepresentation
