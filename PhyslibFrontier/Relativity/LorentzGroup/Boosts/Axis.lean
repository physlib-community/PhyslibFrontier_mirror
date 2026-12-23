/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
/-!

# Boosts along a coordinate axis

## i. Overview

Physlib's `LorentzGroup.boostAxis i t ht` is the boost along the spatial axis `i`, in `3 + 1`
dimensions. It mixes the time direction with the axis `i`. In this module we show that it leaves
the two other, transverse, axes alone: it fixes their basis vectors. So a boost along the direction
of motion of a light wave does not change a transverse polarization vector.

## ii. Key results

- `LorentzGroup.boostAxis_smul_basis_inr_of_ne` : a boost along one axis fixes the basis vector of
  every other spatial axis.

## iii. Table of contents

- A. Transverse directions

## iv. References

* Wikipedia, Lorentz transformation, section Vector transformations, the coordinates
  perpendicular to the direction of relative motion do not change.
  <https://en.wikipedia.org/wiki/Lorentz_transformation#Vector_transformations>.
  [ref: wikipedia_lorentz_transformation]

-/

@[expose] public section

namespace LorentzGroup

open Lorentz.Vector

/-!

## A. Transverse directions

-/

/-- A boost along the spatial axis `i` fixes the basis vector of every other spatial axis `j`.
The boost only acts on the time direction and on the axis `i`. -/
lemma boostAxis_smul_basis_inr_of_ne {i j : Fin 3} (hji : j ≠ i) (t : ℝ) (ht : t ≠ 0) :
    boostAxis i t ht • basis (Sum.inr j) = basis (Sum.inr j) := by
  ext μ
  rw [smul_eq_sum, Finset.sum_eq_single (Sum.inr j) (fun ν _ hν => by
    simp [Ne.symm hν]) (by simp)]
  rw [boostAxis_apply, basis_apply, basis_apply]
  rcases μ with μ | k
  · simp [hji]
  · by_cases hk : k = j
    · subst hk
      simp [hji]
    · simp [hji, hk, Ne.symm hk]

end LorentzGroup
