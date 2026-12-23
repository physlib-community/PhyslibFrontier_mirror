/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.Topology.Algebra.Group.Matrix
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
(`Lorentz.Vector.ofLp_spinOneHalfRepresentation_apply_eq_rep`). The matrices are unitary, so the
action keeps the inner product of spin states. It is also continuous. These are the two conditions
for inducing it to a unitary representation of the Poincaré cover,
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneHalf`.

The basis vector `EuclideanSpace.single 0 1` is spin up along the z axis. The lifted rotation by
the angle `θ` about the z axis multiplies it by `exp(-I θ / 2)`. Spin down,
`EuclideanSpace.single 1 1`, gets the phase `exp(I θ / 2)`. Writing the rotation as `exp(-I θ J_z)`,
the two states have `J_z = ± 1 / 2`. A rotation by `2 π` about any axis multiplies every spin state
by `-1`. No subspace other than zero and `ℂ²` is kept by all rotations, so the representation is
irreducible: spin one-half is a single elementary particle.

## ii. Key results

- `Lorentz.Vector.spinOneHalfRepresentation` : the spin one-half representation of the lifted
  little group of the rest momentum on `ℂ²`.
- `Lorentz.Vector.ofLp_spinOneHalfRepresentation_apply_eq_rep` : it is the left-handed Weyl
  representation.
- `Lorentz.Vector.continuous_spinOneHalfRepresentation_apply` : it is continuous.
- `Lorentz.Vector.norm_spinOneHalfRepresentation_apply` and
  `Lorentz.Vector.inner_spinOneHalfRepresentation_apply` : it is unitary.
- `Lorentz.Vector.spinOneHalfRepresentation_rotationAxis_two_single_zero` and `_single_one` :
  spin up and spin down along the z axis.
- `Lorentz.Vector.spinOneHalfRepresentation_rotationAxis_two_pi` : a rotation by `2 π` acts by
  `-1`.
- `Lorentz.Vector.isIrreducible_spinOneHalfRepresentation` : it is irreducible.

## iii. Table of contents

- A. The spin one-half representation
- B. Continuity and unitarity
- C. Spin rotations
- D. Irreducibility

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Steane, An introduction to spinors, section I, equation (6), the rotation of a spinor about the
  z axis by `diag(exp(-I θ / 2), exp(I θ / 2))`.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S1.E6>. [ref: steane2013_spinors]
* Steane, An introduction to spinors, section II, equations (14)–(17) and the paragraph after
  them, the spin rotations about the coordinate axes and their value `-1` at the angle `2 π`.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S2.E17>. [ref: steane2013_spinors]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup Fermion Complex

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

## B. Continuity and unitarity

-/

/-- The action of the little group on spin states depends continuously on both the little-group
matrix and the spin state. -/
lemma continuous_spinOneHalfRepresentation_apply :
    Continuous fun x : (MulAction.stabilizer (restricted 3) (restMomentum c m : Vector 3)).comap
      toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin 2) =>
      spinOneHalfRepresentation c m x.1 x.2 := by
  have h : Continuous fun x : Matrix (Fin 2) (Fin 2) ℂ × EuclideanSpace ℂ (Fin 2) =>
      Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) x.1 x.2 :=
    Matrix.continuous_uncurry_toEuclideanCLM
  have h' : Continuous fun x : (MulAction.stabilizer (restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup × EuclideanSpace ℂ (Fin 2) =>
      ((x.1.1.1 : Matrix (Fin 2) (Fin 2) ℂ), x.2) := by
    fun_prop
  exact (h.comp h').congr fun x => (spinOneHalfRepresentation_apply x.1 x.2).symm

/-- For a particle of nonzero mass, the little group keeps the length of every spin state, since
its matrices lie in `SU(2)`. -/
lemma norm_spinOneHalfRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer (restricted 3)
    (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) (v : EuclideanSpace ℂ (Fin 2)) :
    ‖spinOneHalfRepresentation c m A v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
      ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2).1) v

/-- For a particle of nonzero mass, the little group keeps the inner product of any two spin
states. So the spin one-half representation is unitary. -/
lemma inner_spinOneHalfRepresentation_apply (hm : m ≠ 0) (A : (MulAction.stabilizer
    (restricted 3) (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup)
    (v w : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (spinOneHalfRepresentation c m A v) (spinOneHalfRepresentation c m A w) =
      inner ℂ v w :=
  ContinuousLinearMap.inner_map_map_of_mem_unitary
    (Unitary.map_mem (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ))
      ((mem_comap_stabilizer_restMomentum_iff hm A.1).mp A.2).1) v w

/-!

## C. Spin rotations

-/

/-- The lifted rotation by the angle `θ` about the z axis multiplies the spin-up state along the z
axis by the phase `exp(-I θ / 2)`. So spin up has `J_z = 1 / 2`. The mass is nonzero. -/
lemma spinOneHalfRepresentation_rotationAxis_two_single_zero (hm : m ≠ 0) (θ : ℝ) :
    spinOneHalfRepresentation c m ⟨rotationAxis 2 θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm 2 θ⟩ (EuclideanSpace.single 0 1) =
      exp (-(θ / 2 : ℝ) * I) • EuclideanSpace.single 0 1 := by
  ext j
  rw [ofLp_spinOneHalfRepresentation_apply, coe_rotationAxis_two,
    exp_mul_I]
  fin_cases j <;> simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]

/-- The lifted rotation by the angle `θ` about the z axis multiplies the spin-down state along the
z axis by the phase `exp(I θ / 2)`. So spin down has `J_z = -1 / 2`. The mass is nonzero. -/
lemma spinOneHalfRepresentation_rotationAxis_two_single_one (hm : m ≠ 0) (θ : ℝ) :
    spinOneHalfRepresentation c m ⟨rotationAxis 2 θ,
      rotationAxis_mem_comap_stabilizer_restMomentum hm 2 θ⟩ (EuclideanSpace.single 1 1) =
      exp ((θ / 2 : ℝ) * I) • EuclideanSpace.single 1 1 := by
  ext j
  rw [ofLp_spinOneHalfRepresentation_apply, coe_rotationAxis_two,
    exp_mul_I]
  fin_cases j <;> simp [Matrix.mulVec, dotProduct]

/-- A rotation by `2 π` about any coordinate axis multiplies every spin state by `-1`. So a
particle of spin one-half changes sign under a full turn. The mass is nonzero. -/
lemma spinOneHalfRepresentation_rotationAxis_two_pi (hm : m ≠ 0) (i : Fin 3)
    (v : EuclideanSpace ℂ (Fin 2)) :
    spinOneHalfRepresentation c m ⟨rotationAxis i (2 * Real.pi),
      rotationAxis_mem_comap_stabilizer_restMomentum hm i _⟩ v = -v := by
  have h : (rotationAxis i (2 * Real.pi)).1 = -1 := by
    rw [rotationAxis_two_pi, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one]
  ext j
  simp [ofLp_spinOneHalfRepresentation_apply, h, Matrix.neg_mulVec]

/-!

## D. Irreducibility

-/

/-- For a particle of nonzero mass, the spin one-half representation is irreducible. Only the zero
subspace and all of `ℂ²` are kept by every rotation. -/
lemma isIrreducible_spinOneHalfRepresentation (hm : m ≠ 0) :
    (spinOneHalfRepresentation c m).IsIrreducible := by
  set e : LeftHandedWeyl ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    LeftHandedWeyl.toFin2ℂEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
      eq_bot_or_eq_top := fun W => ?_ }
  have hP : ∀ M : SL(2, ℂ), M.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ →
      ∀ ψ ∈ W.toSubmodule.comap e.toLinearMap,
        LeftHandedWeyl.rep M ψ ∈ W.toSubmodule.comap e.toLinearMap := fun M hM ψ hψ =>
    W.apply_mem_toSubmodule ⟨M, (mem_comap_stabilizer_restMomentum_iff hm M).mpr hM⟩ hψ
  refine
    (LeftHandedWeyl.eq_bot_or_eq_top_of_forall_mem_specialUnitaryGroup_rep_apply_mem _ hP).imp
      (fun h => ?_) fun h => ?_ <;> refine Subrepresentation.toSubmodule_injective ?_
  · refine (Submodule.eq_bot_iff _).mpr fun u hu => (map_eq_zero_iff e.symm e.symm.injective).mp ?_
    have hu' : e.symm u ∈ W.toSubmodule.comap e.toLinearMap := by simpa using hu
    rwa [h, Submodule.mem_bot] at hu'
  · refine Submodule.eq_top_iff'.mpr fun u => ?_
    simpa using (Submodule.eq_top_iff'.mp h) (e.symm u)

end Vector

end Lorentz
