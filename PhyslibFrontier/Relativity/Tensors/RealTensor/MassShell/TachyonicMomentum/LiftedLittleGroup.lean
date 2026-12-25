/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.TachyonicMomentum.Basic
/-!

# The lifted tachyonic little group as `SL(2, ℝ)`

## i. Overview

A tachyonic particle has a spacelike four-momentum. In a suitable frame it has zero energy and
moves along one spatial axis. Here we take the y axis, so its four-momentum is
`tachyonicMomentum c m 1`, with mass parameter `m` and the speed of light `c`. Its lifted little
group is the group of `SL(2, ℂ)` matrices whose Lorentz transformations fix this four-momentum.

For a nonzero mass parameter these are exactly the `SL(2, ℂ)` matrices with real entries. In this
module we state this as an isomorphism of groups,
`Lorentz.Vector.tachyonicLiftedLittleGroupEquiv`, from `SL(2, ℝ)` to the lifted little group. A
real matrix is sent to the same matrix seen as a complex one. The y axis is chosen because for it
the lifted little group is `SL(2, ℝ)` itself. For the z axis it is `SU(1, 1)`, which is only
conjugate to `SL(2, ℝ)`.

The rotations about the direction of motion belong to the little group. Their lifts
`SL2C.rotationAxis 1 θ` are the real rotation matrices by the half angle `θ / 2`.

Representations of `SL(2, ℝ)` can then be used as representations of the lifted little group,
and induced to the Poincaré group.

## ii. Key results

- `Lorentz.Vector.tachyonicLiftedLittleGroupEquiv` : `SL(2, ℝ)` is isomorphic to the lifted
  little group of the zero-energy four-momentum along the y axis.
- `Lorentz.Vector.coe_tachyonicLiftedLittleGroupEquiv_apply` : the isomorphism sends a real
  matrix to the same matrix with complex entries.
- `Lorentz.Vector.tachyonicLiftedLittleGroupEquiv_symm_apply_val_apply` : the real matrix
  assigned to a lifted little-group element has the same entries.
- `Lorentz.Vector.tachyonicLiftedLittleGroupEquiv_symm_rotationAxis_one` : the lifted rotation
  by `θ` about the y axis corresponds to the real rotation matrix by `θ / 2`.

## iii. Table of contents

- A. The isomorphism with `SL(2, ℝ)`
- B. Rotations about the direction of motion

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the little group of a spacelike momentum.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The isomorphism with `SL(2, ℝ)`

-/

/-- For a nonzero mass parameter `m`, the lifted little group of the zero-energy four-momentum
along the y axis is isomorphic to `SL(2, ℝ)`. Here `c` is the speed of light. A real matrix of
determinant one is sent to the same matrix with complex entries. This is the double cover of the
restricted Lorentz group of the time, x and z directions. -/
noncomputable def tachyonicLiftedLittleGroupEquiv (c : SpeedOfLight) (hm : m ≠ 0) :
    SL(2, ℝ) ≃* (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
      toRestrictedLorentzGroup :=
  (MonoidHom.ofInjective (f := Matrix.SpecialLinearGroup.map (n := Fin 2) Complex.ofRealHom)
    fun _ _ h => Subtype.ext (Matrix.map_injective Complex.ofReal_injective
      (congrArg Subtype.val h))).trans
    (MulEquiv.subgroupCongr (comap_stabilizer_tachyonicMomentum_one_eq_range hm).symm)

/-- The lifted little-group element assigned to a real matrix `B` of determinant one is `B` itself,
seen as a complex matrix. -/
@[simp]
lemma coe_tachyonicLiftedLittleGroupEquiv_apply (hm : m ≠ 0) (B : SL(2, ℝ)) :
    (tachyonicLiftedLittleGroupEquiv c hm B : SL(2, ℂ)) =
      Matrix.SpecialLinearGroup.map Complex.ofRealHom B :=
  rfl

/-- The entries of the lifted little-group element assigned to a real matrix `B` of determinant
one are the entries of `B`. -/
lemma tachyonicLiftedLittleGroupEquiv_apply_val_apply (hm : m ≠ 0) (B : SL(2, ℝ)) (j k : Fin 2) :
    (tachyonicLiftedLittleGroupEquiv c hm B).1.1 j k = (B.1 j k : ℂ) :=
  rfl

/-- The real matrix assigned to a lifted little-group element `A` has the entries of `A`. -/
lemma tachyonicLiftedLittleGroupEquiv_symm_apply_val_apply (hm : m ≠ 0)
    (A : (MulAction.stabilizer (restricted 3) (tachyonicMomentum c m (1 : Fin 3))).comap
      toRestrictedLorentzGroup) (j k : Fin 2) :
    (((tachyonicLiftedLittleGroupEquiv c hm).symm A).1 j k : ℂ) = A.1.1 j k := by
  conv_rhs => rw [← (tachyonicLiftedLittleGroupEquiv c hm).apply_symm_apply A]
  rfl

/-!

## B. Rotations about the direction of motion

-/

/-- For a nonzero mass parameter, the lifted rotation by the angle `θ` about the y axis
corresponds to the real rotation matrix by the half angle `θ / 2`. The y axis is the direction of
motion. -/
lemma tachyonicLiftedLittleGroupEquiv_symm_rotationAxis_one (hm : m ≠ 0) (θ : ℝ) :
    ((tachyonicLiftedLittleGroupEquiv c hm).symm
      ⟨rotationAxis 1 θ, rotationAxis_one_mem_comap_stabilizer_tachyonicMomentum_one hm θ⟩).1 =
      !![Real.cos (θ / 2), -Real.sin (θ / 2); Real.sin (θ / 2), Real.cos (θ / 2)] := by
  ext j k
  apply Complex.ofReal_injective
  rw [tachyonicLiftedLittleGroupEquiv_symm_apply_val_apply, coe_rotationAxis_one]
  fin_cases j <;> fin_cases k <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

end Vector

end Lorentz
