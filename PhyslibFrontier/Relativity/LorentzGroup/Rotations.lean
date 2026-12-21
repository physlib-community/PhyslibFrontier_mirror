/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Rotations
/-!

# Rotations do not mix time and space

## i. Overview

Physlib's `LorentzGroup.Rotations d` are the proper Lorentz transformations that fix the time
direction. In this module we show that their matrices do not mix time and space: the entries
between the time row or column and a spatial row or column vanish. So a rotation does not change
the time component of a Lorentz vector. For a four-momentum, this means a rotation does not change
the energy.

These facts are used for the momentum orbits and the little groups of Wigner's classification of
the particles.

## ii. Key results

- `LorentzGroup.rotation_val_inr_inl` : a rotation does not move the time direction into space.
- `LorentzGroup.rotation_val_inl_inr` : a rotation does not move a spatial direction into time.
- `LorentzGroup.timeComponent_rotation_smul` : a rotation does not change the time component.

## iii. Table of contents

- A. The matrix of a rotation
- B. The time component

## iv. References

* None.

-/

@[expose] public section

namespace LorentzGroup

variable {d : ℕ}

/-!

## A. The matrix of a rotation

-/

/-- A rotation does not move the time direction into space: the entry of its matrix in a spatial
row and the time column vanishes. -/
lemma rotation_val_inr_inl (R : Rotations d) (i : Fin d) : R.1.1 (Sum.inr i) (Sum.inl 0) = 0 := by
  rw [← toVector_apply, toVector_rotation, Lorentz.Vector.basis_apply]
  simp

/-- A rotation does not move a spatial direction into time: the entry of its matrix in the time
row and a spatial column vanishes. -/
lemma rotation_val_inl_inr (R : Rotations d) (i : Fin d) : R.1.1 (Sum.inl 0) (Sum.inr i) = 0 := by
  simpa [transpose_val] using
    rotation_val_inr_inl ⟨transpose R.1, (transpose_mem_rotations R.1).mpr R.2⟩ i

/-!

## B. The time component

-/

/-- A rotation does not change the time component of a Lorentz vector. For a four-momentum, the
energy is the same after the rotation. -/
lemma timeComponent_rotation_smul (R : Rotations d) (p : Lorentz.Vector d) :
    (R.1 • p).timeComponent = p.timeComponent := by
  rw [Lorentz.Vector.timeComponent, Lorentz.Vector.smul_eq_sum, Fintype.sum_sum_type]
  simp [rotation_val_inl_inr, ((mem_rotations_iff R.1).mp R.2).1]

end LorentzGroup
