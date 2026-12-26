/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.PauliLubanski.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# The Pauli–Lubanski vector of a particle at rest

## i. Overview

A particle of mass `m` at rest has the four-momentum `(m c, 0)`, with `c` the speed of light. There
the time component of the Pauli–Lubanski vector vanishes, and its spatial part is `m c J⃗`. Here
`J_i` is the rotation generator `rotation i`. Up to the factor `m c` this is the spin of the
particle.

For a nonzero mass the little group of the particle at rest consists of the spatial rotations. We
show that the components of the Pauli–Lubanski vector obey the rotation algebra, and that they
generate the rotations about the coordinate axes.

## ii. Key results

- `lorentzAlgebra.pauliLubanski_restMomentum_inr` : at rest, the Pauli–Lubanski vector is `m c`
  times the rotation generators.
- `lorentzAlgebra.lie_pauliLubanski_restMomentum` : at rest its components obey the rotation
  algebra.
- `lorentzAlgebra.exp_smul_pauliLubanski_restMomentum_inr` : at rest its components generate the
  rotations about the coordinate axes.

## iii. Table of contents

- A. The components and their brackets
- B. Rotations about the coordinate axes

## iv. References

* Wikipedia contributors, Pauli–Lubanski pseudovector, section Little group (the components in
  terms of rotation and boost generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Little_group>.
  [ref: wikipedia_pauli_lubanski]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, p. 197. For a positive mass the little group acts by an irreducible
  representation of the rotation group, which fixes the spin.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public section

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

namespace lorentzAlgebra

open Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The components and their brackets

-/

/-- For a particle at rest the time component of the Pauli–Lubanski vector vanishes. -/
@[simp]
lemma pauliLubanski_restMomentum_inl (μ : Fin 1) :
    pauliLubanski (restMomentum c m) (Sum.inl μ) = 0 := by
  simp [pauliLubanski_inl, restMomentum_eq_smul_basis]

/-- For a particle at rest the spatial Pauli–Lubanski vector is the rotation generator times the
product of the mass and the speed of light. -/
@[simp]
lemma pauliLubanski_restMomentum_inr (i : Fin 3) :
    pauliLubanski (restMomentum c m) (Sum.inr i) = (m * c.val) • rotation i := by
  simp [pauliLubanski_inr, restMomentum_eq_smul_basis]

/-- For a particle of mass `m` at rest, the spatial components of the Pauli–Lubanski vector obey the
rotation algebra, scaled by the product of the mass and the speed of light `c`. -/
lemma lie_pauliLubanski_restMomentum (i : Fin 3) :
    ⁅pauliLubanski (restMomentum c m) (Sum.inr i),
      pauliLubanski (restMomentum c m) (Sum.inr (i + 1))⁆ =
      (m * c.val) • pauliLubanski (restMomentum c m) (Sum.inr (i + 2)) := by
  simp only [pauliLubanski_restMomentum_inr, smul_lie, lie_smul, lie_rotation_rotation, smul_smul]

/-!

## B. Rotations about the coordinate axes

-/

open Lorentz.SL2C in
/-- For a particle of mass `m` at rest, the exponential of a real number `t` times the spatial
component `i` of the Pauli–Lubanski vector is the rotation about the axis `i` through the angle
`t * (m * c.val)`. Here `c` is the speed of light. It is the Lorentz transformation that
`toLorentzGroup` gives for the element `rotationAxis i (t * (m * c.val))` of `SL(2, ℂ)`. -/
lemma exp_smul_pauliLubanski_restMomentum_inr (t : ℝ) (i : Fin 3) :
    NormedSpace.exp (t • pauliLubanski (restMomentum c m) (Sum.inr i)).1 =
      (toLorentzGroup (rotationAxis i (t * (m * c.val)))).1 := by
  rw [pauliLubanski_restMomentum_inr, smul_smul, toLorentzGroup_rotationAxis]

end lorentzAlgebra
