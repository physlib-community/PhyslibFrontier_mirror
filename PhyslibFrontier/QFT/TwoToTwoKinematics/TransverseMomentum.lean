/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.RelativeMomentum
/-!

# The transverse momentum of two-particle scattering

## i. Overview

The transverse momentum is the component of the outgoing relative momentum orthogonal to the
incoming relative momentum. It is also orthogonal to the total momentum of particles `0` and
`1`, and therefore to the momenta of both incoming particles.

## ii. Key results

- `TwoToTwoKinematics.transverseMomentum` : the transverse momentum.
- `TwoToTwoKinematics.minkowskiProduct_self_transverseMomentum` : its square in terms of the
  masses and the Mandelstam variables.
- `TwoToTwoKinematics.minkowskiProduct_transverseMomentum_momentum_zero` and
  `TwoToTwoKinematics.minkowskiProduct_transverseMomentum_momentum_one` : it is orthogonal to
  the incoming momenta.
- `momentum_two_sub_smul_momentum_zero_add_smul_momentum_one_eq_neg_transverseMomentum` :
  the transverse momentum in terms of the momenta of particles `0`, `1` and `2`.
- `minkowskiProduct_self_momentum_two_sub_eq_minkowskiProduct_self_transverseMomentum` :
  the part of the momentum of particle `2` orthogonal to the incoming momenta has the square of
  the transverse momentum.

## iii. Table of contents

- A. The transverse momentum
- B. Orthogonality
- C. The transverse momentum in terms of the momenta
- D. Lorentz covariance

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

## A. The transverse momentum

-/

variable (Z : TwoToTwoKinematics ComplexVector)

/-- The component of the outgoing relative momentum orthogonal to the incoming relative
momentum. -/
def transverseMomentum : ComplexVector :=
  Z.outgoingRelativeMomentum -
    (minkowskiProduct Z.incomingRelativeMomentum Z.outgoingRelativeMomentum /
      minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum) •
        Z.incomingRelativeMomentum

variable {Z}

/-- The transverse momentum varies continuously with the momenta. -/
lemma continuousAt_transverseMomentum (hs : Z.mandelstam 0 1 ≠ 0)
    (hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0) :
    ContinuousAt transverseMomentum Z := by
  have h := continuousAt_incomingRelativeMomentum hs
  have hq := continuousAt_outgoingRelativeMomentum hs
  have hm := continuous_minkowskiProduct (X := ComplexVector × ComplexVector) continuous_fst
    continuous_snd
  exact hq.sub (((hm.continuousAt.comp₂ h hq).div (hm.continuousAt.comp₂ h h) hr).smul h)

/-- The Minkowski square of the transverse momentum as a function of the mass squares `a`, `b`,
`c`, `d` of the four particles and the Mandelstam variables `s` and `t`. -/
def transverseMomentumSquare (a b c d s t : ℂ) : ℂ :=
  relativeMomentumSquare c d s -
    (((centerOfMassEnergyFraction a b s - centerOfMassEnergyFraction c d s) ^ 2 * s +
      relativeMomentumSquare a b s + relativeMomentumSquare c d s - t) / 2) ^ 2 /
        relativeMomentumSquare a b s

/-- The square of the transverse momentum is fixed by the masses and the Mandelstam variables
`s` and `t`. -/
lemma minkowskiProduct_self_transverseMomentum (hs : Z.mandelstam 0 1 ≠ 0)
    (hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0) :
    minkowskiProduct Z.transverseMomentum Z.transverseMomentum =
      transverseMomentumSquare (Z.momentumSquare 0) (Z.momentumSquare 1) (Z.momentumSquare 2)
        (Z.momentumSquare 3) (Z.mandelstam 0 1) (Z.mandelstam 0 2) := by
  have ht :=
    mandelstam_zero_two_eq_minkowskiProduct_incomingRelativeMomentum_outgoingRelativeMomentum hs
  have hp : minkowskiProduct Z.outgoingRelativeMomentum Z.incomingRelativeMomentum =
      minkowskiProduct Z.incomingRelativeMomentum Z.outgoingRelativeMomentum /
        minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum *
        minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum := by
    rw [ComplexVector.minkowskiProduct_symm, div_mul_cancel₀ _ hr]
  rw [transverseMomentum, minkowskiProduct_sub_smul_self hp,
    minkowskiProduct_self_outgoingRelativeMomentum hs, transverseMomentumSquare, ht,
    ← minkowskiProduct_self_incomingRelativeMomentum hs]
  field_simp
  ring

/-!

## B. Orthogonality

-/

/-- The transverse momentum is orthogonal to the total momentum of particles `0` and `1`. -/
lemma minkowskiProduct_transverseMomentum_totalMomentum (hs : Z.mandelstam 0 1 ≠ 0) :
    minkowskiProduct Z.transverseMomentum Z.totalMomentum = 0 := by
  rw [transverseMomentum, LinearMap.map_sub₂, LinearMap.map_smul₂,
    minkowskiProduct_outgoingRelativeMomentum_totalMomentum hs,
    minkowskiProduct_incomingRelativeMomentum_totalMomentum hs, _root_.smul_zero, sub_zero]

/-- The transverse momentum is orthogonal to the incoming relative momentum. -/
lemma minkowskiProduct_transverseMomentum_incomingRelativeMomentum
    (hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0) :
    minkowskiProduct Z.transverseMomentum Z.incomingRelativeMomentum = 0 :=
  minkowskiProduct_sub_smul_eq_zero (by
    rw [ComplexVector.minkowskiProduct_symm, div_mul_cancel₀ _ hr])

/-- The transverse momentum is orthogonal to the momentum of particle `0`. -/
lemma minkowskiProduct_transverseMomentum_momentum_zero (hs : Z.mandelstam 0 1 ≠ 0)
    (hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0) :
    minkowskiProduct Z.transverseMomentum (Z.momentum 0) = 0 := by
  rw [Z.momentum_zero_eq_smul_totalMomentum_add, map_add, map_smul,
    minkowskiProduct_transverseMomentum_totalMomentum hs,
    minkowskiProduct_transverseMomentum_incomingRelativeMomentum hr, _root_.smul_zero, add_zero]

/-- The transverse momentum is orthogonal to the momentum of particle `1`. -/
lemma minkowskiProduct_transverseMomentum_momentum_one (hs : Z.mandelstam 0 1 ≠ 0)
    (hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0) :
    minkowskiProduct Z.transverseMomentum (Z.momentum 1) = 0 := by
  rw [Z.momentum_one_eq_smul_totalMomentum_sub, map_sub, map_smul,
    minkowskiProduct_transverseMomentum_totalMomentum hs,
    minkowskiProduct_transverseMomentum_incomingRelativeMomentum hr, _root_.smul_zero, sub_zero]

/-!

## C. The transverse momentum in terms of the momenta

-/

variable (Z)

/-- Subtracting suitable multiples of the momenta of particles `0` and `1` from the momentum of
particle `2` leaves minus the transverse momentum. -/
lemma momentum_two_sub_smul_momentum_zero_add_smul_momentum_one_eq_neg_transverseMomentum :
    let α := centerOfMassEnergyFraction (Z.momentumSquare 0) (Z.momentumSquare 1)
      (Z.mandelstam 0 1)
    let γ := centerOfMassEnergyFraction (Z.momentumSquare 2) (Z.momentumSquare 3)
      (Z.mandelstam 0 1)
    let μ := minkowskiProduct Z.incomingRelativeMomentum Z.outgoingRelativeMomentum /
      minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum
    Z.momentum 2 - (-(γ + μ * (1 - α)) • Z.momentum 0 + -(γ - μ * α) • Z.momentum 1) =
      -Z.transverseMomentum := by
  intro α γ μ
  have h0 : Z.momentum 0 = α • Z.totalMomentum + Z.incomingRelativeMomentum :=
    Z.momentum_zero_eq_smul_totalMomentum_add
  have h1 : Z.momentum 1 = (1 - α) • Z.totalMomentum - Z.incomingRelativeMomentum :=
    Z.momentum_one_eq_smul_totalMomentum_sub
  have h2 : Z.momentum 2 = -(γ • Z.totalMomentum + Z.outgoingRelativeMomentum) :=
    Z.momentum_two_eq_neg_smul_totalMomentum_add
  have he : Z.transverseMomentum =
      Z.outgoingRelativeMomentum - μ • Z.incomingRelativeMomentum := rfl
  rw [h0, h1, h2, he]
  module

variable {Z}

/-- The part of the momentum of particle `2` orthogonal to the momenta of particles `0` and `1`
has the same Minkowski square as the transverse momentum. -/
lemma minkowskiProduct_self_momentum_two_sub_eq_minkowskiProduct_self_transverseMomentum
    (hs : Z.mandelstam 0 1 ≠ 0)
    (hr : minkowskiProduct Z.incomingRelativeMomentum Z.incomingRelativeMomentum ≠ 0) {a b : ℂ}
    (h0 : minkowskiProduct (Z.momentum 2 - (a • Z.momentum 0 + b • Z.momentum 1))
      (Z.momentum 0) = 0)
    (h1 : minkowskiProduct (Z.momentum 2 - (a • Z.momentum 0 + b • Z.momentum 1))
      (Z.momentum 1) = 0) :
    minkowskiProduct (Z.momentum 2 - (a • Z.momentum 0 + b • Z.momentum 1))
        (Z.momentum 2 - (a • Z.momentum 0 + b • Z.momentum 1)) =
      minkowskiProduct Z.transverseMomentum Z.transverseMomentum := by
  obtain ⟨v, hv⟩ : ∃ v, v = Z.momentum 2 - (a • Z.momentum 0 + b • Z.momentum 1) := ⟨_, rfl⟩
  rw [← hv] at h0 h1 ⊢
  have hvk (x y : ℂ) : minkowskiProduct v (x • Z.momentum 0 + y • Z.momentum 1) = 0 := by
    rw [map_add, map_smul, map_smul, h0, h1, _root_.smul_zero, _root_.smul_zero, add_zero]
  have hek (x y : ℂ) : minkowskiProduct Z.transverseMomentum
      (x • Z.momentum 0 + y • Z.momentum 1) = 0 := by
    rw [map_add, map_smul, map_smul, minkowskiProduct_transverseMomentum_momentum_zero hs hr,
      minkowskiProduct_transverseMomentum_momentum_one hs hr, _root_.smul_zero,
      _root_.smul_zero, add_zero]
  have h2 := sub_eq_iff_eq_add.mp
    Z.momentum_two_sub_smul_momentum_zero_add_smul_momentum_one_eq_neg_transverseMomentum
  calc minkowskiProduct v v
      = minkowskiProduct v (Z.momentum 2 - (a • Z.momentum 0 + b • Z.momentum 1)) := by rw [← hv]
    _ = minkowskiProduct v (Z.momentum 2) := by rw [map_sub, hvk, sub_zero]
    _ = -minkowskiProduct Z.transverseMomentum v := by
      rw [h2, map_add, hvk, add_zero, map_neg, ComplexVector.minkowskiProduct_symm]
    _ = -minkowskiProduct Z.transverseMomentum (Z.momentum 2) := by
      rw [hv, map_sub, hek, sub_zero]
    _ = minkowskiProduct Z.transverseMomentum Z.transverseMomentum := by
      rw [h2, map_add, hek, add_zero, map_neg, neg_neg]

variable (Z)

/-!

## D. Lorentz covariance

-/

/-- A complex Lorentz transformation of the momenta transforms the transverse momentum. -/
@[simp]
lemma transverseMomentum_complexLorentzGroup_smul (L : complexLorentzGroup) :
    (L • Z).transverseMomentum = L.val Z.transverseMomentum := by
  simp only [transverseMomentum, incomingRelativeMomentum_complexLorentzGroup_smul,
    outgoingRelativeMomentum_complexLorentzGroup_smul, minkowskiProduct_complexLorentzGroup_apply,
    map_sub, map_smul]

end

end TwoToTwoKinematics
