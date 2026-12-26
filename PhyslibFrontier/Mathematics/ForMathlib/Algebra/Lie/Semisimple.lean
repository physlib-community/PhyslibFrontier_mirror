/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Basic
/-!

# A semisimple Lie algebra is its own derived algebra

## i. Overview

A semisimple Lie algebra `L` is the sum of its minimal non-zero ideals, which are non-abelian. Each
of these is spanned by its own brackets, so `L` is too. That is, `⁅L, L⁆ = L`. A linear map out of
`L` that vanishes on every bracket is therefore zero. Mathlib has the statement for each minimal
ideal, `lie_eq_self_of_isAtom_of_nonabelian`, but not for `L`.

## ii. Key results

- `LieAlgebra.IsSemisimple.lie_top_top` : a semisimple Lie algebra is its own derived algebra.
- `LieAlgebra.IsSemisimple.linearMap_eq_zero_of_forall_lie` : a linear map that vanishes on every
  bracket of a semisimple Lie algebra is zero.

## iii. Table of contents

- A. The derived algebra

## iv. References

* Wikipedia contributors, Semisimple Lie algebra, section Basic properties (a semisimple Lie
  algebra is equal to its derived algebra).
  <https://en.wikipedia.org/wiki/Semisimple_Lie_algebra#Basic_properties>.
  [ref: wikipedia_semisimple_lie_algebra]

-/

@[expose] public section

namespace LieAlgebra

namespace IsSemisimple

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [IsSemisimple R L]
  [AddCommGroup M] [Module R M]

/-!

## A. The derived algebra

-/

variable (R L) in
/-- A semisimple Lie algebra is its own derived algebra. -/
lemma lie_top_top : ⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← sSup_atoms_eq_top (R := R) (L := L)]
  refine sSup_le fun I hI => ?_
  rw [← lie_eq_self_of_isAtom_of_nonabelian I hI (non_abelian_of_isAtom I hI),
    sSup_atoms_eq_top]
  exact LieSubmodule.mono_lie le_top le_top

/-- A linear map that vanishes on every bracket of a semisimple Lie algebra is zero. -/
lemma linearMap_eq_zero_of_forall_lie (f : L →ₗ[R] M) (hf : ∀ x y : L, f ⁅x, y⁆ = 0) : f = 0 := by
  have h : (⁅(⊤ : LieIdeal R L), (⊤ : LieIdeal R L)⁆ : LieIdeal R L).toSubmodule ≤
      LinearMap.ker f := by
    rw [LieSubmodule.lieIdeal_oper_eq_linear_span', Submodule.span_le]
    rintro _ ⟨x, -, y, -, rfl⟩
    exact hf x y
  rw [lie_top_top] at h
  exact LinearMap.ext fun x => h (LieSubmodule.mem_top x)

end IsSemisimple

end LieAlgebra
