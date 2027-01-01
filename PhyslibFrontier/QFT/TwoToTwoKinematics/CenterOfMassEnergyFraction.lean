/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Mandelstam
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Topology
/-!

# Centre-of-mass energy fractions of two-particle scattering

## i. Overview

Two particles with mass squares `a` and `b` and invariant square `w` of their total momentum
carry fixed fractions of that momentum along its direction. We define this fraction and show
that it gives the product of each momentum with the total momentum of the incoming pair.

## ii. Key results

- `TwoToTwoKinematics.centerOfMassEnergyFraction` : the energy fraction.
- `TwoToTwoKinematics.relativeMomentumSquare` : the square of a relative momentum in terms of
  the masses.
- `TwoToTwoKinematics.minkowskiProduct_momentum_zero_totalMomentum` and
  `TwoToTwoKinematics.minkowskiProduct_neg_momentum_two_totalMomentum` : the products of the
  momenta of particles `0` and `2` with the total momentum of particles `0` and `1`.

## iii. Table of contents

- A. The energy fraction and the relative momentum square
- B. Products with the total momentum of the incoming pair

## iv. References

* Mizera, Crossing symmetry in the planar limit, section I, paragraph Conventions, the
  Mandelstam variables and mass-shell conditions with all momenta incoming.
  <https://ar5iv.labs.arxiv.org/html/2104.12776#S1>. [ref: mizera2021_crossing]

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector

noncomputable section

/-!

## A. The energy fraction and the relative momentum square

-/

/-- The fraction of the centre-of-mass energy carried by the first of two particles with mass
squares `a` and `b`, when the Minkowski square of their total momentum is `w`. -/
def centerOfMassEnergyFraction (a b w : ℂ) : ℂ := (w + a - b) / (2 * w)

/-- The Minkowski square of the relative momentum of two particles with mass squares `a` and
`b`, when the Minkowski square of their total momentum is `w`. -/
def relativeMomentumSquare (a b w : ℂ) : ℂ := a - centerOfMassEnergyFraction a b w ^ 2 * w

/-- The centre-of-mass energy fraction of particle `i` in the pair `i`, `j`, computed with the
Mandelstam variable `s`, varies continuously with the momenta. -/
lemma continuousAt_centerOfMassEnergyFraction {Z : TwoToTwoKinematics ComplexVector}
    (hs : Z.mandelstam 0 1 ≠ 0) (i j : Fin 4) :
    ContinuousAt (fun W : TwoToTwoKinematics ComplexVector => centerOfMassEnergyFraction
      (W.momentumSquare i) (W.momentumSquare j) (W.mandelstam 0 1)) Z := by
  have h := (continuous_mandelstam 0 1).continuousAt (x := Z)
  exact ((h.add (continuous_momentumSquare i).continuousAt).sub
    (continuous_momentumSquare j).continuousAt).div (continuousAt_const.mul h)
    (mul_ne_zero two_ne_zero hs)

/-!

## B. Products with the total momentum of the incoming pair

-/

variable {Z : TwoToTwoKinematics ComplexVector}

/-- The product of the momentum of particle `0` with the total momentum of particles `0` and
`1` is its energy fraction times the Mandelstam variable `s`. -/
lemma minkowskiProduct_momentum_zero_totalMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct (Z.momentum 0) Z.totalMomentum =
      centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) *
        Z.mandelstam 0 1 := by
  have h01 : Z.mandelstam 0 1 = Z.momentumSquare 0 +
      2 * minkowskiProduct (Z.momentum 0) (Z.momentum 1) + Z.momentumSquare 1 := by
    rw [mandelstam_eq_complexVector_minkowskiProduct,
      momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 0),
      momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 1),
      ComplexVector.minkowskiProduct_add_add_self]
  have hc : minkowskiProduct (Z.momentum 0) Z.totalMomentum =
      Z.momentumSquare 0 + minkowskiProduct (Z.momentum 0) (Z.momentum 1) := by
    rw [totalMomentum_eq_momentum_zero_add_momentum_one, map_add,
      momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 0)]
  rw [hc, centerOfMassEnergyFraction]
  field_simp
  linear_combination -h01

/-- The product of the reversed momentum of particle `2` with the total momentum of particles
`0` and `1` is its energy fraction times the Mandelstam variable `s`. -/
lemma minkowskiProduct_neg_momentum_two_totalMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct (-Z.momentum 2) Z.totalMomentum =
      centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3) (Z.mandelstam 0 1) *
        Z.mandelstam 0 1 := by
  have h23 : Z.momentumSquare 3 = Z.mandelstam 0 1 +
      2 * minkowskiProduct Z.totalMomentum (Z.momentum 2) + Z.momentumSquare 2 := by
    rw [momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 3),
      momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 2),
      momentum_three_eq_neg_totalMomentum_add, ComplexVector.minkowskiProduct_neg_neg,
      ComplexVector.minkowskiProduct_add_add_self, minkowskiProduct_self_totalMomentum]
  rw [LinearMap.map_neg₂, ComplexVector.minkowskiProduct_symm, centerOfMassEnergyFraction]
  field_simp
  linear_combination h23

end

end TwoToTwoKinematics
