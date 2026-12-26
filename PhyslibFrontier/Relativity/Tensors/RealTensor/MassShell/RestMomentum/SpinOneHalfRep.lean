/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.Basic
/-!

# The spin one-half representation of the massive little group

## i. Overview

A particle of nonzero mass `m` at rest has the four-momentum `restMomentum c m`, where `c` is the
speed of light. The `SL(2, ℂ)` matrices that leave it unchanged form `SU(2)`
(`Lorentz.Vector.mem_comap_stabilizer_restMomentum_iff`). They are the lifted rotations, and they
turn the spin of the particle at rest.

For a particle of spin one-half the spin states at rest are the vectors of `ℂ²`. In this module
`ℂ²` is the Hilbert space `EuclideanSpace ℂ (Fin 2)`, with its usual inner product. A little-group
matrix acts on a spin state by matrix multiplication. This is the action of
`Fermion.LeftHandedWeyl.rep` on the components of a left-handed Weyl spinor
(`Lorentz.Vector.ofLp_spinOneHalfRepresentation_apply_eq_rep`).

This is the case `n = 1` of the spin `n / 2` representation `Lorentz.Vector.spinRepresentation`, by
`Lorentz.Vector.spinRepresentation_one`. Its unitarity, its continuity, the phases of spin up and
spin down under rotations and its irreducibility are proved there for every spin.

## ii. Key results

- `Lorentz.Vector.spinOneHalfRepresentation` : the spin one-half representation of the lifted
  little group of the rest momentum on `ℂ²`.
- `Lorentz.Vector.ofLp_spinOneHalfRepresentation_apply_eq_rep` : it is the left-handed Weyl
  representation.

## iii. Table of contents

- A. The spin one-half representation

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup Fermion

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The spin one-half representation

-/

/-- The spin one-half representation of the lifted little group of the rest momentum of a particle
of mass `m`, with `c` the speed of light. The spin states are the vectors of the Hilbert space
`ℂ²`. A little-group matrix acts on them by matrix multiplication. -/
def spinOneHalfRepresentation (c : SpeedOfLight) (m : ℝ) :
    Representation ℂ ((MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (EuclideanSpace ℂ (Fin 2)) where
  toFun A := (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A.1.1 :
    EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2))
  map_one' := by simp
  map_mul' A B := by simp

/-- A little-group matrix acts on a spin state through the continuous linear map of its matrix. -/
lemma spinOneHalfRepresentation_apply (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 2)) :
    spinOneHalfRepresentation c m A v = Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) A.1.1 v := rfl

/-- The components of the new spin state are the matrix of the little-group element times the
components of the old one. -/
lemma ofLp_spinOneHalfRepresentation_apply (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 2)) :
    (spinOneHalfRepresentation c m A v).ofLp = Matrix.mulVec A.1.1 v.ofLp := rfl

/-- The spin one-half representation is the left-handed Weyl representation of Physlib,
restricted to the little group. The components of the new spin state are those of the left-handed
Weyl spinor with the old components, transformed by `Fermion.LeftHandedWeyl.rep`. -/
lemma ofLp_spinOneHalfRepresentation_apply_eq_rep (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 2)) :
    (spinOneHalfRepresentation c m A v).ofLp = (LeftHandedWeyl.rep A.1 ⟨v.ofLp⟩).val := rfl

end Vector

end Lorentz
