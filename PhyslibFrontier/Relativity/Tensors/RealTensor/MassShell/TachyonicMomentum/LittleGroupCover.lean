/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Boosts.Basic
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

We also write the transformation of `2 + 1` dimensions out as an explicit matrix in the entries
of `B`. The two spatial axes of `2 + 1` dimensions are the x axis (`0 : Fin 2`) and the z axis
(`1 : Fin 2`). The standard elements of `SL(2, ℝ)` then give the familiar transformations. A real
rotation matrix by the half angle `θ / 2` gives the rotation by `θ` about the y axis, the
direction of motion. A diagonal matrix gives a boost along the z axis. A symmetric matrix with
entries `cosh (r / 2)` and `sinh (r / 2)` gives a boost along the x axis. A shear matrix
`!![1, s; 0, 1]` gives a null rotation. These are the elliptic, hyperbolic and parabolic elements
of `SL(2, ℝ)`.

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
- `Lorentz.Vector.tachyonicLittleGroupCover_val` : the matrix of the Lorentz transformation in the
  entries of the real matrix.
- `Lorentz.Vector.tachyonicLittleGroupCover_val_of_val_eq_cos_sin` : a real rotation matrix by
  `θ / 2` gives the rotation by `θ` about the y axis.
- `Lorentz.Vector.coe_tachyonicLittleGroupCover_eq_boost_one_of_val_eq_exp` : a diagonal matrix
  gives Physlib's boost along the z axis.
- `Lorentz.Vector.coe_tachyonicLittleGroupCover_eq_boost_zero_of_val_eq_cosh_sinh` : a symmetric
  matrix of `cosh` and `sinh` gives Physlib's boost along the x axis.
- `Lorentz.Vector.tachyonicLittleGroupCover_val_of_val_eq_transvection` : a shear matrix gives a
  null rotation.

## iii. Table of contents

- A. The homomorphism from `SL(2, ℝ)`
- B. The double cover
- C. The matrix of the double cover
- D. Rotations, boosts and null rotations

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 192 (the little group of a spacelike four-momentum is the
  homogeneous Lorentz group of `2 + 1` dimensions).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/192>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the little group of a spacelike momentum.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, SL2(R), section Iwasawa or KAN decomposition, the rotation, diagonal and shear
  matrices as the elliptic, hyperbolic and parabolic elements.
  <https://en.wikipedia.org/wiki/SL2(R)#Iwasawa_or_KAN_decomposition>. [ref: wikipedia_sl2r]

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

/-!

## C. The matrix of the double cover

-/

/-- The matrix of the Lorentz transformation of `2 + 1` dimensions given by a real matrix `B` of
determinant one, in terms of the entries `B.1 j k` of `B`. Its rows and columns are ordered as
time, x and z. -/
lemma tachyonicLittleGroupCover_val (B : SL(2, ℝ)) :
    (tachyonicLittleGroupCover B).1.1 = Matrix.fromBlocks
      !![(B.1 0 0 ^ 2 + B.1 0 1 ^ 2 + B.1 1 0 ^ 2 + B.1 1 1 ^ 2) / 2]
      !![-(B.1 0 0 * B.1 0 1 + B.1 1 0 * B.1 1 1),
        (B.1 0 1 ^ 2 + B.1 1 1 ^ 2 - B.1 0 0 ^ 2 - B.1 1 0 ^ 2) / 2]
      !![-(B.1 0 0 * B.1 1 0 + B.1 0 1 * B.1 1 1);
        (B.1 1 0 ^ 2 + B.1 1 1 ^ 2 - B.1 0 0 ^ 2 - B.1 0 1 ^ 2) / 2]
      !![B.1 0 0 * B.1 1 1 + B.1 0 1 * B.1 1 0, B.1 0 0 * B.1 1 0 - B.1 0 1 * B.1 1 1;
        B.1 0 0 * B.1 0 1 - B.1 1 0 * B.1 1 1,
        (B.1 0 0 ^ 2 + B.1 1 1 ^ 2 - B.1 0 1 ^ 2 - B.1 1 0 ^ 2) / 2] := by
  ext μ ν
  rw [tachyonicLittleGroupCover_val_apply]
  apply Complex.ofReal_injective
  rw [toLorentzGroup_eq_trace, PauliMatrix.trace_pauliSelfAdjoint'_mul_apply]
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [PauliMatrix.pauliSelfAdjoint'_inl_val, PauliMatrix.pauliSelfAdjoint'_inr_val,
      PauliMatrix.pauliMatrix_inl_zero_eq_one, PauliMatrix.pauliMatrix_inr_zero,
      PauliMatrix.pauliMatrix_inr_two, Matrix.mul_apply, Fin.sum_univ_two, Fin.succAbove] <;>
    ring

/-!

## D. Rotations, boosts and null rotations

-/

/-- The real rotation matrix by the half angle `θ / 2` gives the rotation by the angle `θ` about
the y axis, in the plane of the x and z axes. It leaves the time direction alone. -/
lemma tachyonicLittleGroupCover_val_of_val_eq_cos_sin (B : SL(2, ℝ)) (θ : ℝ)
    (hB : B.1 = !![Real.cos (θ / 2), -Real.sin (θ / 2); Real.sin (θ / 2), Real.cos (θ / 2)]) :
    (tachyonicLittleGroupCover B).1.1 = Matrix.fromBlocks 1 0 0
      !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ] := by
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul, mul_div_cancel₀ θ two_ne_zero]
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul, mul_div_cancel₀ θ two_ne_zero]
  rw [tachyonicLittleGroupCover_val, hB, hc, hs]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp <;> nlinarith [Real.sin_sq_add_cos_sq (θ / 2)]

/-- The real diagonal matrix with entries `exp (r / 2)` and `exp (-(r / 2))` gives Physlib's boost
along the z axis with velocity `tanh r`, that is with rapidity `r`. -/
lemma coe_tachyonicLittleGroupCover_eq_boost_one_of_val_eq_exp (B : SL(2, ℝ)) (r : ℝ)
    (hB : B.1 = !![Real.exp (r / 2), 0; 0, Real.exp (-(r / 2))]) :
    (tachyonicLittleGroupCover B : LorentzGroup 2) =
      boost (1 : Fin 2) (Real.tanh r) (abs_lt.2 ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩) := by
  have h1 : Real.exp (r / 2) ^ 2 = Real.exp r := by rw [← Real.exp_natCast_mul]; ring_nf
  have h2 : Real.exp (-(r / 2)) ^ 2 = Real.exp (-r) := by rw [← Real.exp_natCast_mul]; ring_nf
  have hp : Real.exp (r / 2) * Real.exp (-(r / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  ext μ ν
  rw [tachyonicLittleGroupCover_val, hB]
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [h1, h2, hp, γ_tanh_mul_tanh, boost_inl_0_inr_other, boost_inr_other_inl_0,
      boost_inr_other_inr, boost_inr_self_inr_other] <;>
    simp only [γ_tanh, Real.cosh_eq, Real.sinh_eq] <;> ring

/-- The real symmetric matrix with diagonal entries `cosh (r / 2)` and off-diagonal entries
`sinh (r / 2)` gives Physlib's boost along the x axis with velocity `tanh r`, that is with
rapidity `r`. -/
lemma coe_tachyonicLittleGroupCover_eq_boost_zero_of_val_eq_cosh_sinh (B : SL(2, ℝ)) (r : ℝ)
    (hB : B.1 = !![Real.cosh (r / 2), Real.sinh (r / 2); Real.sinh (r / 2), Real.cosh (r / 2)]) :
    (tachyonicLittleGroupCover B : LorentzGroup 2) =
      boost (0 : Fin 2) (Real.tanh r) (abs_lt.2 ⟨Real.neg_one_lt_tanh r, Real.tanh_lt_one r⟩) := by
  have hc : Real.cosh r = Real.cosh (r / 2) ^ 2 + Real.sinh (r / 2) ^ 2 := by
    rw [← Real.cosh_two_mul, mul_div_cancel₀ r two_ne_zero]
  have hp : Real.sinh (r / 2) * Real.cosh (r / 2) = Real.sinh r / 2 := by
    have h := Real.sinh_two_mul (r / 2)
    rw [mul_div_cancel₀ r two_ne_zero] at h
    linarith
  ext μ ν
  rw [tachyonicLittleGroupCover_val, hB]
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [γ_tanh_mul_tanh, boost_inl_0_inr_other, boost_inr_other_inl_0, boost_inr_other_inr,
      boost_inr_self_inr_other] <;> (try rw [γ_tanh]) <;>
    linarith [hc, hp, Real.cosh_sq_sub_sinh_sq (r / 2)]

/-- The shear matrix `Matrix.transvection 0 1 s`, which is `!![1, s; 0, 1]`, gives a null rotation.
It fixes the light-like vector of `2 + 1` dimensions with time component one, x component zero
and z component minus one. -/
lemma tachyonicLittleGroupCover_val_of_val_eq_transvection (B : SL(2, ℝ)) (s : ℝ)
    (hB : B.1 = Matrix.transvection 0 1 s) :
    (tachyonicLittleGroupCover B).1.1 = Matrix.fromBlocks
      !![1 + s ^ 2 / 2] !![-s, s ^ 2 / 2] !![-s; -(s ^ 2 / 2)]
      !![1, -s; s, 1 - s ^ 2 / 2] := by
  rw [tachyonicLittleGroupCover_val, hB]
  ext μ ν
  rcases μ with μ | μ <;> rcases ν with ν | ν <;> fin_cases μ <;> fin_cases ν <;>
    simp [Matrix.transvection] <;> ring

end Vector

end Lorentz
