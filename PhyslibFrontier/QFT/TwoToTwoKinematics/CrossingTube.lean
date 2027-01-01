/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.PairForwardTube
/-!

# The crossing tube between the s- and the u-channel

## i. Overview

The crossing tube consists of the complex kinematics whose imaginary parts put the total
four-momentum of the particles `0` and `1` in the open forward light cone and that of the
particles `0` and `3` in the open backward light cone. The Mandelstam variable `s` of the
particles `0` and `1` then has positive imaginary part at real parts in the physical region of the
`s`-channel, where these two particles are incoming. The Mandelstam variable `u` of the particles
`0` and `3` has negative imaginary part at real parts in the physical region of the `u`-channel,
where the particles `0` and `3` are incoming. The two channels are therefore approached from
opposite sides, as crossing symmetry requires.

## ii. Key results

- `TwoToTwoKinematics.crossingTube` : the crossing tube.
- `TwoToTwoKinematics.mandelstam_zero_one_im_pos_of_mem_crossingTube` : the Mandelstam variable of
  the particles `0` and `1` has positive imaginary part at real parts where they are incoming.
- `TwoToTwoKinematics.mandelstam_zero_three_im_neg_of_mem_crossingTube` : the Mandelstam variable of
  the particles `0` and `3` has negative imaginary part at real parts where they are incoming.

## iii. Table of contents

- A. The crossing tube

## iv. References

* Bros, Epstein and Glaser, A proof of the crossing property for two-particle amplitudes in
  general quantum field theory, Commun. Math. Phys. 1 (1965) 240–264, abstract on page 240, the
  analytic continuation of the amplitudes of the three processes.
  <https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-1/issue-3/A-proof-of-the-crossing-property-for-two-particle-amplitudes/cmp/1103758775.pdf#page=1>.
  [ref: bros_epstein_glaser_1965]

-/

@[expose] public section

open Lorentz.Vector

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector

variable {c : SpeedOfLight} {m : Fin 4 → ℝ} {Z : TwoToTwoKinematics ComplexVector}

/-!

## A. The crossing tube

-/

/-- The complex kinematics in which the total four-momentum of the particles `0` and `1` is in the
forward tube and that of the particles `0` and `3` is in the backward tube. -/
def crossingTube : Set (TwoToTwoKinematics ComplexVector) :=
  pairForwardTube 0 1 ∩ pairBackwardTube 0 3

/-- The complex kinematics with the total four-momentum of the particles `0` and `1` in the forward
tube and that of the particles `0` and `3` in the backward tube form an open set. -/
lemma isOpen_crossingTube : IsOpen crossingTube :=
  isOpen_pairForwardTube.inter isOpen_pairBackwardTube

/-- In complex kinematics with the total four-momentum of the particles `0` and `1` in the forward
tube and that of the particles `0` and `3` in the backward tube, the Mandelstam variable `s` of the
particles `0` and `1` has positive imaginary part when the real four-momenta are in the physical
region where these two particles are incoming. -/
lemma mandelstam_zero_one_im_pos_of_mem_crossingTube (hZ : Z ∈ crossingTube)
    (hK : Z.map realPart ∈ physicalRegion c m 0 1) : 0 < (Z.mandelstam 0 1).im :=
  mandelstam_im_pos_of_mem_pairForwardTube Z hZ.1 hK

/-- In complex kinematics with the total four-momentum of the particles `0` and `1` in the forward
tube and that of the particles `0` and `3` in the backward tube, the Mandelstam variable `u` of the
particles `0` and `3` has negative imaginary part when the real four-momenta are in the physical
region where these two particles are incoming. -/
lemma mandelstam_zero_three_im_neg_of_mem_crossingTube (hZ : Z ∈ crossingTube)
    (hK : Z.map realPart ∈ physicalRegion c m 0 3) : (Z.mandelstam 0 3).im < 0 :=
  mandelstam_im_neg_of_mem_pairBackwardTube Z hZ.2 hK

end TwoToTwoKinematics
