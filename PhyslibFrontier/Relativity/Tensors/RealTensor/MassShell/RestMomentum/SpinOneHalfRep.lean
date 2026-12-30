/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PhyslibFrontier.Relativity.Fermions.Weyl.LeftHanded
public import PhyslibFrontier.Relativity.Fermions.Weyl.Metric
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

The spin flip of a spin state `ξ` is the spin state `metricRaw *ᵥ star ξ`. Here `star ξ` is the
complex conjugate and `metricRaw` is Physlib's spinor metric `!![0, 1; -1, 0]`. The spin flip is
antilinear. It sends spin up to minus spin down, and spin down to spin up. Applied twice it gives
minus the spin state, by `Fermion.metricRaw_mulVec_star_metricRaw_mulVec_star`. It commutes with
every rotation of the little group. Followed by the chirality, charge conjugation of a solution
of the Dirac equation at rest is the spin flip of its spin state. This is shown in the module on
`Fermion.Dirac.chargeConjugationEquiv`.

## ii. Key results

- `Lorentz.Vector.spinOneHalfRepresentation` : the spin one-half representation of the lifted
  little group of the rest momentum on `ℂ²`.
- `Lorentz.Vector.ofLp_spinOneHalfRepresentation_apply_eq_rep` : it is the left-handed Weyl
  representation.
- `Lorentz.Vector.spinOneHalfRepresentation_toLp_metricRaw_mulVec_star` : the spin flip commutes
  with the rotations of the little group.

## iii. Table of contents

- A. The spin one-half representation
- B. The spin flip

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, the flipped spin
  state `ξ^{-s} = -i σ² (ξ^s)*`, which is minus the spin flip here. [ref: peskin_schroeder_qft]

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

/-!

## B. The spin flip

-/

open Matrix in
/-- For a particle of nonzero mass at rest, the spin flip of a spin state, the spinor metric
applied to its complex conjugate, commutes with every rotation of the little group. -/
lemma spinOneHalfRepresentation_toLp_metricRaw_mulVec_star (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup) (ξ : EuclideanSpace ℂ (Fin 2)) :
    spinOneHalfRepresentation c m A (WithLp.toLp 2 (metricRaw *ᵥ star ξ.ofLp)) =
      WithLp.toLp 2 (metricRaw *ᵥ star (spinOneHalfRepresentation c m A ξ).ofLp) := by
  have hA := (mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_spinOneHalfRepresentation_apply, ofLp_spinOneHalfRepresentation_apply,
    star_mulVec_eq_map_star_mulVec, mulVec_mulVec, mulVec_mulVec, metricRaw_comm_star,
    inverse_coe, coe_inv_of_mem_specialUnitaryGroup hA, conjTranspose_conjTranspose]

end Vector

end Lorentz
