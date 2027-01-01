/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.CenterOfMassEnergyFraction
public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
/-!

# Relative momenta of two-particle scattering

## i. Overview

The total momentum of particles `0` and `1` splits each incoming momentum into an energy
fraction of the total and a relative momentum orthogonal to it. The outgoing momenta split in
the same way. This is the centre-of-mass description of the scattering, written without
choosing a frame.

## ii. Key results

- `TwoToTwoKinematics.incomingRelativeMomentum` : the relative momentum of the incoming pair.
- `TwoToTwoKinematics.outgoingRelativeMomentum` : the relative momentum of the outgoing pair.
- `TwoToTwoKinematics.incomingRelativeMomentum_complexLorentzGroup_smul` and
  `TwoToTwoKinematics.outgoingRelativeMomentum_complexLorentzGroup_smul` : Lorentz covariance.
- `mandelstam_zero_two_eq_minkowskiProduct_incomingRelativeMomentum_outgoingRelativeMomentum` :
  the momentum transfer `t` in terms of the Mandelstam variable `s`, the masses and the
  relative momenta.

## iii. Table of contents

- A. The relative momenta
- B. Orthogonality to the total momentum
- C. The squares of the relative momenta
- D. The momentum transfer
- E. Lorentz covariance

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

## A. The relative momenta

-/

variable (Z : TwoToTwoKinematics ComplexVector)

/-- The part of the momentum of particle `0` left after removing its energy fraction of the
total momentum of particles `0` and `1`. -/
def incomingRelativeMomentum : ComplexVector :=
  Z.momentum 0 - centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1)
    (Z.mandelstam 0 1) • Z.totalMomentum

/-- The momentum of particle `0` is its energy fraction of the total momentum of particles `0`
and `1` plus the incoming relative momentum. -/
lemma momentum_zero_eq_smul_totalMomentum_add : Z.momentum 0 =
    centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) •
      Z.totalMomentum + Z.incomingRelativeMomentum :=
  (add_sub_cancel _ _).symm

/-- The momentum of particle `1` is the rest of the total momentum of particles `0` and `1`
minus the incoming relative momentum. -/
lemma momentum_one_eq_smul_totalMomentum_sub : Z.momentum 1 =
    (1 - centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1)
      (Z.mandelstam 0 1)) • Z.totalMomentum - Z.incomingRelativeMomentum := by
  rw [incomingRelativeMomentum, totalMomentum_eq_momentum_zero_add_momentum_one]
  module

/-- The part of the reversed momentum of particle `2` left after removing its energy fraction
of the total momentum of particles `0` and `1`. -/
def outgoingRelativeMomentum : ComplexVector :=
  -Z.momentum 2 - centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3)
    (Z.mandelstam 0 1) • Z.totalMomentum

/-- The reversed momentum of particle `2` is its energy fraction of the total momentum of
particles `0` and `1` plus the outgoing relative momentum. -/
lemma momentum_two_eq_neg_smul_totalMomentum_add : Z.momentum 2 =
    -(centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3) (Z.mandelstam 0 1) •
      Z.totalMomentum + Z.outgoingRelativeMomentum) := by
  rw [outgoingRelativeMomentum, add_sub_cancel, neg_neg]

/-- The reversed momentum of particle `3` is the rest of the total momentum of particles `0`
and `1` minus the outgoing relative momentum. -/
lemma momentum_three_eq_neg_smul_totalMomentum_sub : Z.momentum 3 =
    -((1 - centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3)
      (Z.mandelstam 0 1)) • Z.totalMomentum - Z.outgoingRelativeMomentum) := by
  rw [momentum_three_eq_neg_totalMomentum_add, Z.momentum_two_eq_neg_smul_totalMomentum_add]
  module

variable {Z}

/-- The incoming relative momentum varies continuously with the momenta. -/
lemma continuousAt_incomingRelativeMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    ContinuousAt incomingRelativeMomentum Z :=
  (continuous_momentum 0).continuousAt.sub ((continuousAt_centerOfMassEnergyFraction hs 0 1).smul
    ((continuous_momentum 0).add (continuous_momentum 1)).continuousAt)

/-- The outgoing relative momentum varies continuously with the momenta. -/
lemma continuousAt_outgoingRelativeMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    ContinuousAt outgoingRelativeMomentum Z :=
  (continuous_momentum 2).continuousAt.neg.sub
    ((continuousAt_centerOfMassEnergyFraction hs 2 3).smul
      ((continuous_momentum 0).add (continuous_momentum 1)).continuousAt)

/-!

## B. Orthogonality to the total momentum

-/

/-- The incoming relative momentum is orthogonal to the total momentum of particles `0` and
`1`. -/
lemma minkowskiProduct_incomingRelativeMomentum_totalMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct Z.incomingRelativeMomentum Z.totalMomentum = 0 :=
  minkowskiProduct_sub_smul_eq_zero (minkowskiProduct_momentum_zero_totalMomentum hs)

/-- The outgoing relative momentum is orthogonal to the total momentum of particles `0` and
`1`. -/
lemma minkowskiProduct_outgoingRelativeMomentum_totalMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct Z.outgoingRelativeMomentum Z.totalMomentum = 0 :=
  minkowskiProduct_sub_smul_eq_zero (minkowskiProduct_neg_momentum_two_totalMomentum hs)

/-!

## C. The squares of the relative momenta

-/

/-- The square of the incoming relative momentum is fixed by the Mandelstam variable `s` and the
incoming masses. -/
lemma minkowskiProduct_self_incomingRelativeMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum =
      relativeMomentumSquare (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) := by
  refine (minkowskiProduct_sub_smul_self
    (minkowskiProduct_momentum_zero_totalMomentum hs)).trans ?_
  rw [relativeMomentumSquare, momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 0),
    minkowskiProduct_self_totalMomentum]

/-- The square of the outgoing relative momentum is fixed by the Mandelstam variable `s` and the
outgoing masses. -/
lemma minkowskiProduct_self_outgoingRelativeMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct Z.outgoingRelativeMomentum Z.outgoingRelativeMomentum =
      relativeMomentumSquare (Z.momentumSquare 2) (Z.momentumSquare 3) (Z.mandelstam 0 1) := by
  refine (minkowskiProduct_sub_smul_self
    (minkowskiProduct_neg_momentum_two_totalMomentum hs)).trans ?_
  rw [ComplexVector.minkowskiProduct_neg_neg, relativeMomentumSquare,
    momentumSquare_eq_complexVector_minkowskiProduct (Z := Z) (i := 2),
    minkowskiProduct_self_totalMomentum]

/-- The part of the momentum of particle `1` orthogonal to the momentum of particle `0` has a
Minkowski square fixed by the Mandelstam variable `s`, the square of the incoming relative
momentum and the mass square of particle `0`. -/
lemma minkowskiProduct_self_momentum_one_sub_smul_momentum_zero (hs : Z.mandelstam 0 1 ≠ 0)
    (h0 : Z.momentumSquare 0 ≠ 0) :
    let a := minkowskiProduct (Z.momentum 1) (Z.momentum 0) / Z.momentumSquare 0
    minkowskiProduct (Z.momentum 1 - a • Z.momentum 0) (Z.momentum 1 - a • Z.momentum 0) =
      Z.mandelstam 0 1 *
        minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum /
        Z.momentumSquare 0 := by
  intro a
  have h01 : Z.mandelstam 0 1 = Z.momentumSquare 0 +
      2 * minkowskiProduct (Z.momentum 1) (Z.momentum 0) + Z.momentumSquare 1 := by
    rw [mandelstam_eq_complexVector_minkowskiProduct, ComplexVector.minkowskiProduct_add_add_self,
      ComplexVector.minkowskiProduct_symm (Z.momentum 0) (Z.momentum 1),
      ← momentumSquare_eq_complexVector_minkowskiProduct,
      ← momentumSquare_eq_complexVector_minkowskiProduct]
  rw [minkowskiProduct_sub_smul_self (v := Z.momentum 1) (P := Z.momentum 0) (α := a)
      (div_mul_cancel₀ _ h0).symm, ← momentumSquare_eq_complexVector_minkowskiProduct,
    ← momentumSquare_eq_complexVector_minkowskiProduct,
    minkowskiProduct_self_incomingRelativeMomentum hs, relativeMomentumSquare,
    centerOfMassEnergyFraction]
  simp only [a]
  field_simp
  rw [h01]
  ring

/-!

## D. The momentum transfer

-/

/-- The momentum transfer `t` is fixed by the Mandelstam variable `s`, the masses and the
Minkowski product of the incoming and outgoing relative momenta. -/
lemma mandelstam_zero_two_eq_minkowskiProduct_incomingRelativeMomentum_outgoingRelativeMomentum
    (hs : Z.mandelstam 0 1 ≠ 0) :
    Z.mandelstam 0 2 =
      (centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) -
        centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3)
          (Z.mandelstam 0 1)) ^ 2 * Z.mandelstam 0 1 +
      relativeMomentumSquare (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) +
      relativeMomentumSquare (Z.momentumSquare 2) (Z.momentumSquare 3) (Z.mandelstam 0 1) -
      2 * minkowskiProduct Z.incomingRelativeMomentum Z.outgoingRelativeMomentum := by
  have hv : Z.momentum 0 + Z.momentum 2 =
      (centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.mandelstam 0 1) -
        centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3)
          (Z.mandelstam 0 1)) • Z.totalMomentum +
      (Z.incomingRelativeMomentum - Z.outgoingRelativeMomentum) := by
    have h0 := Z.momentum_zero_eq_smul_totalMomentum_add
    have h2 := Z.momentum_two_eq_neg_smul_totalMomentum_add
    conv_lhs => rw [h0, h2]
    module
  rw [← minkowskiProduct_self_incomingRelativeMomentum hs,
    ← minkowskiProduct_self_outgoingRelativeMomentum hs,
    mandelstam_eq_complexVector_minkowskiProduct, hv]
  simp only [map_add, map_sub, map_smul, LinearMap.add_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul, ComplexVector.minkowskiProduct_symm Z.totalMomentum,
    ComplexVector.minkowskiProduct_symm Z.outgoingRelativeMomentum Z.incomingRelativeMomentum,
    minkowskiProduct_incomingRelativeMomentum_totalMomentum hs,
    minkowskiProduct_outgoingRelativeMomentum_totalMomentum hs,
    minkowskiProduct_self_totalMomentum]
  ring

/-!

## E. Lorentz covariance

-/

variable (L : complexLorentzGroup) (Z)

/-- A complex Lorentz transformation of the momenta transforms the incoming relative
momentum. -/
@[simp]
lemma incomingRelativeMomentum_complexLorentzGroup_smul :
    (L • Z).incomingRelativeMomentum = L.val Z.incomingRelativeMomentum := by
  simp only [incomingRelativeMomentum, momentum_complexLorentzGroup_smul,
    momentumSquare_complexLorentzGroup_smul, mandelstam_complexLorentzGroup_smul,
    totalMomentum_complexLorentzGroup_smul, map_sub, map_smul]

/-- A complex Lorentz transformation of the momenta transforms the outgoing relative
momentum. -/
@[simp]
lemma outgoingRelativeMomentum_complexLorentzGroup_smul :
    (L • Z).outgoingRelativeMomentum = L.val Z.outgoingRelativeMomentum := by
  simp only [outgoingRelativeMomentum, momentum_complexLorentzGroup_smul,
    momentumSquare_complexLorentzGroup_smul, mandelstam_complexLorentzGroup_smul,
    totalMomentum_complexLorentzGroup_smul, map_sub, map_neg, map_smul]

end

end TwoToTwoKinematics
