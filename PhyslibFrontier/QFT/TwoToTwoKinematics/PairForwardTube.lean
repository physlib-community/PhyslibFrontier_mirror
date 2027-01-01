/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.PhysicalRegion
public import PhyslibFrontier.QFT.TwoToTwoKinematics.Topology
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ForwardTube
/-!

# Tubes of complex two-particle kinematics

## i. Overview

Analytic continuation of a scattering amplitude moves the four-momenta off the real axis, with
the imaginary part of the total four-momentum of a pair of particles in the open forward light
cone. The set of such complex kinematics is the tube of the pair. The backward tube has the
imaginary part in the open backward light cone.

When the real four-momenta are in the physical region of a channel, the imaginary part of the
Mandelstam variable of the incoming pair has a definite sign in the tube of that pair. It is
positive in the forward tube and negative in the backward tube.

## ii. Key results

- `TwoToTwoKinematics.pairForwardTube` : the tube of a pair of particles.
- `TwoToTwoKinematics.isOpen_pairForwardTube` : the complex kinematics with the total
  four-momentum of two particles in the forward tube form an open set.
- `TwoToTwoKinematics.mandelstam_im_pos_of_mem_pairForwardTube` : the imaginary part of the
  Mandelstam variable of the incoming pair is positive in the forward tube.
- `TwoToTwoKinematics.mandelstam_im_neg_of_mem_pairBackwardTube` : the imaginary part of the
  Mandelstam variable of the incoming pair is negative in the backward tube.

## iii. Table of contents

- A. The tube of a pair of particles
- B. Signs of the imaginary parts of the Mandelstam variables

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

variable {c : SpeedOfLight} {m : Fin 4 → ℝ} {i j : Fin 4}

/-!

## A. The tube of a pair of particles

-/

/-- The complex kinematics in which the total four-momentum of the particles `i` and `j` is in the
forward tube. -/
def pairForwardTube (i j : Fin 4) : Set (TwoToTwoKinematics ComplexVector) :=
  {Z | Z.momentum i + Z.momentum j ∈ forwardTube}

/-- The complex kinematics in which the total four-momentum of the particles `i` and `j` is in the
backward tube. -/
def pairBackwardTube (i j : Fin 4) : Set (TwoToTwoKinematics ComplexVector) :=
  {Z | Z.momentum i + Z.momentum j ∈ backwardTube}

/-- The complex kinematics in which the total four-momentum of the particles `i` and `j` is in the
forward tube form an open set. -/
lemma isOpen_pairForwardTube : IsOpen (pairForwardTube i j) :=
  isOpen_forwardTube.preimage ((continuous_momentum i).add (continuous_momentum j))

/-- The complex kinematics in which the total four-momentum of the particles `i` and `j` is in the
backward tube form an open set. -/
lemma isOpen_pairBackwardTube : IsOpen (pairBackwardTube i j) :=
  isOpen_backwardTube.preimage ((continuous_momentum i).add (continuous_momentum j))

/-!

## B. Signs of the imaginary parts of the Mandelstam variables

-/

variable (Z : TwoToTwoKinematics ComplexVector)

/-- The Mandelstam variable of two particles has positive imaginary part when their total
four-momentum is in the forward tube and the real four-momenta are in the physical region where
these two particles are incoming. -/
lemma mandelstam_im_pos_of_mem_pairForwardTube (hZ : Z ∈ pairForwardTube i j)
    (hK : Z.map realPart ∈ physicalRegion c m i j) : 0 < (Z.mandelstam i j).im := by
  rw [mandelstam_eq_complexVector_minkowskiProduct]
  have h := causallyFollows_zero_momentum_add_of_mem_physicalRegion hK
  have h0 := momentum_add_ne_zero_of_mem_physicalRegion hK
  simp only [map_momentum, ← map_add] at h h0
  exact minkowskiProduct_self_im_pos_of_mem_forwardTube hZ h h0

/-- The Mandelstam variable of two particles has negative imaginary part when their total
four-momentum is in the backward tube and the real four-momenta are in the physical region where
these two particles are incoming. -/
lemma mandelstam_im_neg_of_mem_pairBackwardTube (hZ : Z ∈ pairBackwardTube i j)
    (hK : Z.map realPart ∈ physicalRegion c m i j) : (Z.mandelstam i j).im < 0 := by
  rw [mandelstam_eq_complexVector_minkowskiProduct]
  have h := causallyFollows_zero_momentum_add_of_mem_physicalRegion hK
  have h0 := momentum_add_ne_zero_of_mem_physicalRegion hK
  simp only [map_momentum, ← map_add] at h h0
  exact minkowskiProduct_self_im_neg_of_mem_backwardTube hZ h h0

end TwoToTwoKinematics
