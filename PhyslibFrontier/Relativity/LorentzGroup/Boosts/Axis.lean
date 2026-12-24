/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
public import PhyslibFrontier.Relativity.LorentzAlgebra.ExponentialMap
/-!

# Boosts along a coordinate axis

## i. Overview

Physlib's `LorentzGroup.boostAxis i t ht` is the boost along the spatial axis `i`, in `3 + 1`
dimensions. It mixes the time direction with the axis `i`. In this module we show that it leaves
the two other, transverse, axes alone: it fixes their basis vectors. So a boost along the direction
of motion of a light wave does not change a transverse polarization vector.

Physlib parametrises these boosts by a nonzero real number `t`, and `ht` is the proof that
`t ≠ 0`. We relate this parameter to the rapidity. For `t = exp(-η / 2)` the boost is `exp(η K_i)`,
the exponential of `η` times Physlib's boost generator `K_i` (`lorentzAlgebra.boost i`). This is
the boost of rapidity `η` along the positive axis `i`. So for positive `t` the rapidity is
`η = -2 log t`. The lift `Lorentz.SL2C.boostAxis i t ht` to `SL(2, ℂ)` is then
`exp(-η σ_i / 2)`, with `σ_i` the Pauli matrix of the axis
(`lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_boost`).

## ii. Key results

- `LorentzGroup.boostAxis_smul_basis_inr_of_ne` : a boost along one axis fixes the basis vector of
  every other spatial axis.
- `LorentzGroup.coe_boostAxis_exp_neg_div_two_eq_exp_smul_boost` : the boost with parameter
  `exp(-η / 2)` is the exponential of `η` times the boost generator.

## iii. Table of contents

- A. Transverse directions
- B. Boosts as exponentials of the boost generators

## iv. References

* Wikipedia, Lorentz transformation, section Vector transformations, the coordinates
  perpendicular to the direction of relative motion do not change.
  <https://en.wikipedia.org/wiki/Lorentz_transformation#Vector_transformations>.
  [ref: wikipedia_lorentz_transformation]
* Wikipedia, Lorentz transformation, subsection Lie group SO+(3,1), the boost of rapidity `ζ`
  as the exponential `exp(-ζ K)` of the boost generator (there the boost is of the frame, hence
  the sign).
  <https://en.wikipedia.org/wiki/Lorentz_transformation#Lie_group_SO+(3,1)>.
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

/-!

## B. Boosts as exponentials of the boost generators

-/

/-- The boost along the axis `i` with Physlib's parameter `exp(-η / 2)` is `exp(η K_i)`, with
`K_i` Physlib's boost generator `lorentzAlgebra.boost i`. It is the boost of rapidity `η`: it
takes a particle at rest to one moving along the positive axis `i` with rapidity `η`. -/
lemma coe_boostAxis_exp_neg_div_two_eq_exp_smul_boost (i : Fin 3) (η : ℝ) :
    (boostAxis i (Real.exp (-η / 2)) (Real.exp_pos _).ne').1 =
      NormedSpace.exp (η • lorentzAlgebra.boost i).1 := by
  have h1 : Real.exp (-η / 2) ^ 2 = Real.exp (-η) := by
    rw [sq, ← Real.exp_add]
    ring_nf
  have h2 : (Real.exp (-η / 2))⁻¹ ^ 2 = Real.exp η := by
    rw [inv_pow, h1, ← Real.exp_neg, neg_neg]
  rw [lorentzAlgebra.exp_smul_boost]
  ext a b
  rw [boostAxis_apply, h1, h2, Real.cosh_eq, Real.sinh_eq]
  fin_cases i <;> rcases a with a | a <;> rcases b with b | b <;> fin_cases a <;> fin_cases b <;>
    simp [pow_two, Matrix.mul_apply, lorentzAlgebra.boost_val_apply, -lorentzAlgebra.boost_val] <;>
    ring

end LorentzGroup
