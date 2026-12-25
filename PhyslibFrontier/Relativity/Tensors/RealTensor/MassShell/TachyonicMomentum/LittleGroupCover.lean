/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.TachyonicMomentum.LiftedLittleGroup
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.TachyonicMomentum.LittleGroupEquiv
/-!

# `SL(2, ℝ)` as the double cover of the tachyonic little group

## i. Overview

A tachyonic particle moving along the y axis with zero energy has the four-momentum
`tachyonicMomentum c m 1`, with mass parameter `m` and the speed of light `c`. For a nonzero mass
parameter its little group is the restricted Lorentz group `SO⁺(1, 2)` of the time, x and z
directions (`Lorentz.Vector.tachyonicLittleGroupEquiv`). Its lifted little group in `SL(2, ℂ)` is
`SL(2, ℝ)` (`Lorentz.Vector.tachyonicLiftedLittleGroupEquiv`).

In this module we put the two together. A real matrix `B` of determinant one gives a Lorentz
transformation in `3 + 1` dimensions through `SL2C.toLorentzGroup`. This transformation fixes the
four-momentum along the y axis. Leaving out the y axis gives a restricted Lorentz transformation
of `2 + 1` dimensions. This is the homomorphism `Lorentz.Vector.tachyonicLittleGroupCover` from
`SL(2, ℝ)` to the restricted Lorentz group of `2 + 1` dimensions. It does not depend on the mass
parameter or on the speed of light.

It is the double cover `SL(2, ℝ) → SO⁺(1, 2)`. Every restricted Lorentz transformation of
`2 + 1` dimensions comes from a real matrix. Exactly two real matrices, `B` and `-B`, give the
same transformation. So the representations of the lifted tachyonic little group are the
representations of `SL(2, ℝ)`. These can be induced to the Poincaré group.

## ii. Key results

- `Lorentz.Vector.tachyonicLittleGroupCover` : the homomorphism from `SL(2, ℝ)` to the restricted
  Lorentz group of `2 + 1` dimensions.
- `Lorentz.Vector.insertAxis_tachyonicLittleGroupCover` : inserting the y axis back gives the
  Lorentz transformation of the real matrix in `3 + 1` dimensions.
- `Lorentz.Vector.tachyonicLittleGroupCover_eq_comp` : for every speed of light and nonzero mass
  parameter, it is the composition of the two isomorphisms with `SL2C.toRestrictedLorentzGroup`.
- `Lorentz.Vector.tachyonicLittleGroupCover_surjective` : it is surjective.
- `Lorentz.Vector.tachyonicLittleGroupCover_eq_one_iff` : its kernel is `{1, -1}`.
- `Lorentz.Vector.tachyonicLittleGroupCover_eq_iff` : two real matrices give the same Lorentz
  transformation exactly when they are equal or opposite.

## iii. Table of contents

- A. The homomorphism from `SL(2, ℝ)`
- B. The double cover

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the little group of a spacelike momentum.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

open MatrixGroups SL2C LorentzGroup

/-!

## A. The homomorphism from `SL(2, ℝ)`

-/

/-- The homomorphism from `SL(2, ℝ)` to the restricted Lorentz group of `2 + 1` dimensions. A real
matrix of determinant one lies in the lifted little group of the zero-energy four-momentum along
the y axis. Its Lorentz transformation lies in the little group. Leaving out the y axis gives a
restricted Lorentz transformation of the time, x and z directions. The definition uses Physlib's
default speed of light, one, and the mass parameter one. The result is the same for every speed
of light and nonzero mass parameter. -/
noncomputable def tachyonicLittleGroupCover : SL(2, ℝ) →* restricted 2 :=
  ((tachyonicLittleGroupEquiv default one_ne_zero (1 : Fin 3)).symm.toMonoidHom.comp
    (toRestrictedLorentzGroup.subgroupComap _)).comp
    (tachyonicLiftedLittleGroupEquiv default one_ne_zero).toMonoidHom

/-- Inserting the y axis back into the Lorentz transformation of `2 + 1` dimensions given by a
real matrix `B` gives the Lorentz transformation of `B` in `3 + 1` dimensions. -/
@[simp]
lemma insertAxis_tachyonicLittleGroupCover (B : SL(2, ℝ)) :
    insertAxis (1 : Fin 3) (tachyonicLittleGroupCover B : LorentzGroup 2) =
      toLorentzGroup (Matrix.SpecialLinearGroup.map Complex.ofRealHom B) :=
  insertAxis_tachyonicLittleGroupEquiv_symm_apply default one_ne_zero 1 _

/-- The Lorentz transformation of `2 + 1` dimensions given by a real matrix `B` has the matrix
entries of the Lorentz transformation of `B` in `3 + 1` dimensions, away from the y axis. Here
`(1 : Fin 3).succAbove` sends the x and z axes to their places among the three spatial axes. -/
lemma tachyonicLittleGroupCover_val_apply (B : SL(2, ℝ)) (μ ν : Fin 1 ⊕ Fin 2) :
    (tachyonicLittleGroupCover B).1.1 μ ν =
      (toLorentzGroup (Matrix.SpecialLinearGroup.map Complex.ofRealHom B)).1
        (Sum.map id (1 : Fin 3).succAbove μ) (Sum.map id (1 : Fin 3).succAbove ν) := by
  rw [← insertAxis_tachyonicLittleGroupCover B, insertAxis_val_map_map]

/-- For every speed of light `c` and nonzero mass parameter `m`, the homomorphism is the
composition of three maps. The first identifies `SL(2, ℝ)` with the lifted little group. The
second sends it to the little group by `SL2C.toRestrictedLorentzGroup`. The third identifies the
little group with the restricted Lorentz group of `2 + 1` dimensions. -/
lemma tachyonicLittleGroupCover_eq_comp {m : ℝ} (c : SpeedOfLight) (hm : m ≠ 0) :
    ((tachyonicLittleGroupEquiv c hm (1 : Fin 3)).symm.toMonoidHom.comp
      (toRestrictedLorentzGroup.subgroupComap _)).comp
      (tachyonicLiftedLittleGroupEquiv c hm).toMonoidHom = tachyonicLittleGroupCover := by
  ext B : 1
  refine Subtype.ext (insertAxis_injective (1 : Fin 3) ?_)
  rw [insertAxis_tachyonicLittleGroupCover]
  exact insertAxis_tachyonicLittleGroupEquiv_symm_apply c hm 1 _

/-!

## B. The double cover

-/

/-- Every restricted Lorentz transformation of `2 + 1` dimensions comes from a real matrix of
determinant one. -/
lemma tachyonicLittleGroupCover_surjective : Function.Surjective tachyonicLittleGroupCover :=
  (tachyonicLittleGroupEquiv default one_ne_zero (1 : Fin 3)).symm.surjective.comp
    ((MonoidHom.subgroupComap_surjective _ _ toRestrictedLorentzGroup_surjective).comp
      (tachyonicLiftedLittleGroupEquiv default one_ne_zero).surjective)

/-- A real matrix `B` of determinant one gives the identity transformation exactly when it is the
identity matrix or minus the identity matrix. -/
lemma tachyonicLittleGroupCover_eq_one_iff (B : SL(2, ℝ)) :
    tachyonicLittleGroupCover B = 1 ↔ B = 1 ∨ B = -1 := by
  rw [← OneMemClass.coe_eq_one, ← (insertAxis_injective (1 : Fin 3)).eq_iff, map_one,
    insertAxis_tachyonicLittleGroupCover, toLorentzGroup_eq_one_iff]
  refine or_congr ⟨fun h => ?_, fun h => by simp [h]⟩
    ⟨fun h => ?_, fun h => by simpa [h] using (Complex.ofRealHom.mapMatrix (m := Fin 2)).map_neg 1⟩
    <;> ext j k <;> have hjk := congrFun (congrFun h j) k <;> fin_cases j <;> fin_cases k <;>
    simp at hjk ⊢ <;> exact_mod_cast hjk

/-- Two real matrices of determinant one give the same Lorentz transformation of `2 + 1`
dimensions exactly when they are equal or opposite. -/
lemma tachyonicLittleGroupCover_eq_iff (B B' : SL(2, ℝ)) :
    tachyonicLittleGroupCover B = tachyonicLittleGroupCover B' ↔ B' = B ∨ B' = -B := by
  rw [eq_comm, ← mul_inv_eq_one, ← map_inv, ← map_mul, tachyonicLittleGroupCover_eq_one_iff,
    mul_inv_eq_one, mul_inv_eq_iff_eq_mul, neg_one_mul]

/-- A real matrix `B` of determinant one and its opposite `-B` give the same Lorentz
transformation. -/
@[simp]
lemma tachyonicLittleGroupCover_neg (B : SL(2, ℝ)) :
    tachyonicLittleGroupCover (-B) = tachyonicLittleGroupCover B :=
  ((tachyonicLittleGroupCover_eq_iff B (-B)).mpr (Or.inr rfl)).symm

end Vector

end Lorentz
