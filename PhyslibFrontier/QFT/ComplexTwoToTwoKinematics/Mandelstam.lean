/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.ComplexTwoToTwoKinematics.Basic
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Mandelstam
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.MinkowskiProduct
/-!

# The complex Mandelstam invariants

## i. Overview

Crossing symmetry says that the amplitudes of three scattering processes are boundary values of one
analytic function of the Mandelstam variables `s`, `t` and `u`. This function is defined for complex
values of the variables. In this module we define the Mandelstam invariants of complex
four-momenta. The invariant of two particles is the Minkowski square of their total four-momentum.

The complex invariants have the properties of the real ones. Conservation of four-momentum gives
each of `s`, `t` and `u` a second form and fixes their sum. Relabelling the particles permutes
them. For real four-momenta they are the real Mandelstam invariants.

## ii. Key results

- `ComplexTwoToTwoKinematics.mandelstam` : the Mandelstam invariant of two of the four particles.
- `ComplexTwoToTwoKinematics.mandelstam_ofReal` : for real four-momenta it is the real Mandelstam
  invariant.
- `ComplexTwoToTwoKinematics.mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three`:
  the sum of the three Mandelstam variables.
- `ComplexTwoToTwoKinematics.swap_smul_mandelstam` : crossing exchanges two Mandelstam variables.

## iii. Table of contents

- A. The Mandelstam invariants
- B. Conservation of four-momentum
- C. Crossing

## iv. References

* Mizera, Crossing symmetry in the planar limit, section IV.A.1, the Mandelstam invariants along
  a path through complex four-momenta.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S4.SS1.SSS1>. [ref: mizera2021_crossing]
* Wikipedia, Mandelstam variables, section Sum, the sum of the three variables for real
  four-momenta.
  <https://en.wikipedia.org/wiki/Mandelstam_variables#Sum>. [ref: wikipedia_mandelstam_variables]

-/

@[expose] public section

namespace ComplexTwoToTwoKinematics

open Lorentz.ComplexVector

variable (K : ComplexTwoToTwoKinematics)

/-!

## A. The Mandelstam invariants

-/

/-- The Mandelstam invariant of the particles `i` and `j`, the Minkowski square of their total
complex four-momentum. All four-momenta are counted as incoming. The Mandelstam variables `s`, `t`
and `u` are the invariants of the particle pairs `0, 1`, `0, 2` and `0, 3`. -/
noncomputable def mandelstam (i j : Fin 4) : ℂ :=
  minkowskiProduct (K.momentum i + K.momentum j) (K.momentum i + K.momentum j)

/-- The Mandelstam invariant of two particles is the Minkowski square of their total complex
four-momentum. -/
lemma mandelstam_eq_minkowskiProduct (i j : Fin 4) : K.mandelstam i j =
    minkowskiProduct (K.momentum i + K.momentum j) (K.momentum i + K.momentum j) := rfl

/-- The Mandelstam invariant of two particles does not depend on their order. -/
lemma mandelstam_comm (i j : Fin 4) : K.mandelstam i j = K.mandelstam j i := by
  rw [mandelstam_eq_minkowskiProduct, mandelstam_eq_minkowskiProduct, add_comm]

/-- For real four-momenta, the complex Mandelstam invariants are the real ones. -/
@[simp]
lemma mandelstam_ofReal (K : TwoToTwoKinematics 3) (i j : Fin 4) :
    (ofReal K).mandelstam i j = K.mandelstam i j := by
  rw [mandelstam_eq_minkowskiProduct, ofReal_momentum, ofReal_momentum, ← map_add,
    minkowskiProduct_ofReal, TwoToTwoKinematics.mandelstam_eq_minkowskiProduct]

/-!

## B. Conservation of four-momentum

-/

/-- The Mandelstam variable `s` is the same for the particles `0` and `1` as for the particles
`2` and `3`, by conservation of four-momentum. -/
lemma mandelstam_zero_one_eq_mandelstam_two_three : K.mandelstam 0 1 = K.mandelstam 2 3 := by
  rw [mandelstam_eq_minkowskiProduct, mandelstam_eq_minkowskiProduct,
    K.momentum_zero_add_momentum_one, minkowskiProduct_neg_neg]

/-- The Mandelstam variable `t` is the same for the particles `0` and `2` as for the particles
`1` and `3`, by conservation of four-momentum. -/
lemma mandelstam_zero_two_eq_mandelstam_one_three : K.mandelstam 0 2 = K.mandelstam 1 3 := by
  rw [mandelstam_eq_minkowskiProduct, mandelstam_eq_minkowskiProduct,
    K.momentum_zero_add_momentum_two, minkowskiProduct_neg_neg]

/-- The Mandelstam variable `u` is the same for the particles `0` and `3` as for the particles
`1` and `2`, by conservation of four-momentum. -/
lemma mandelstam_zero_three_eq_mandelstam_one_two : K.mandelstam 0 3 = K.mandelstam 1 2 := by
  rw [mandelstam_eq_minkowskiProduct, mandelstam_eq_minkowskiProduct,
    K.momentum_zero_add_momentum_three, minkowskiProduct_neg_neg]

/-- The three Mandelstam variables `s`, `t` and `u` add up to the sum of the Minkowski squares of
the four complex four-momenta. -/
lemma mandelstam_zero_one_add_mandelstam_zero_two_add_mandelstam_zero_three :
    K.mandelstam 0 1 + K.mandelstam 0 2 + K.mandelstam 0 3 =
      ∑ i, minkowskiProduct (K.momentum i) (K.momentum i) := by
  have h : minkowskiProduct (K.momentum 0)
      (K.momentum 0 + K.momentum 1 + K.momentum 2 + K.momentum 3) = 0 := by
    rw [← Fin.sum_univ_four, K.sum_momentum, map_zero]
  simp only [map_add] at h
  simp only [mandelstam_eq_minkowskiProduct, minkowskiProduct_add_add_self, Fin.sum_univ_four]
  linear_combination 2 * h

/-!

## C. Crossing

-/

/-- Relabelling by the permutation `σ` gives the Mandelstam invariant of the particles `i` and
`j` to the particles `σ i` and `σ j`. -/
@[simp]
lemma perm_smul_mandelstam_apply (σ : Equiv.Perm (Fin 4)) (i j : Fin 4) :
    (σ • K).mandelstam (σ i) (σ j) = K.mandelstam i j := by
  rw [mandelstam_eq_minkowskiProduct, perm_smul_momentum_apply, perm_smul_momentum_apply,
    mandelstam_eq_minkowskiProduct]

/-- Exchanging the labels `a` and `b` of two particles turns the Mandelstam invariant of a third
particle `i` with `a` into the one it had with `b`. -/
lemma swap_smul_mandelstam {i a b : Fin 4} (hia : i ≠ a) (hib : i ≠ b) :
    (Equiv.swap a b • K).mandelstam i a = K.mandelstam i b := by
  have h := K.perm_smul_mandelstam_apply (Equiv.swap a b) i b
  rwa [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_right] at h

end ComplexTwoToTwoKinematics
