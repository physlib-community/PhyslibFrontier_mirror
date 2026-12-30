/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ComplexLorentzGroup
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-!

# Complex boosts and rotations about a common axis

## i. Overview

A boost along the first spatial axis mixes energy divided by the speed of light with the
longitudinal momentum. A rotation around that axis mixes the two transverse components.
We allow independent complex values for the rapidity and rotation angle. In particular,
a boost of imaginary rapidity `π * I` together with a half turn reverses all four components.
This gives an explicit continuation from the identity to space-time inversion.

## ii. Key results

- `Lorentz.ComplexVector.boostRotation` combines the two transformations.
- `Lorentz.ComplexVector.boostRotation_pi_mul_I_pi_apply` gives space-time inversion.

## iii. Table of contents

- A. Action on components
- B. Complex Lorentz transformations

## iv. References

-/

@[expose] public section

namespace Lorentz.ComplexVector

noncomputable section

open Complex
open scoped Real

/-!

## A. Action on components

-/

/-- The linear map for a longitudinal boost of rapidity `z` and a transverse rotation
through an angle `w`, using the first spatial axis as the longitudinal axis. -/
def boostRotationLinearMap (z w : ℂ) : ComplexVector →ₗ[ℂ] ComplexVector where
  toFun p := ⟨Sum.elim (fun _ => cosh z * p.val (.inl 0) + sinh z * p.val (.inr 0))
    ![sinh z * p.val (.inl 0) + cosh z * p.val (.inr 0),
      cos w * p.val (.inr 1) - sin w * p.val (.inr 2),
      sin w * p.val (.inr 1) + cos w * p.val (.inr 2)]⟩
  map_add' p q := by
    apply ComplexVector.ext
    funext μ
    cases μ with
    | inl => simp [mul_add]; ring
    | inr i => fin_cases i <;> simp <;> ring
  map_smul' a p := by
    apply ComplexVector.ext
    funext μ
    cases μ with
    | inl => simp; ring
    | inr i => fin_cases i <;> simp <;> ring

lemma boostRotationLinearMap_val (z w : ℂ) (p : ComplexVector) :
    (boostRotationLinearMap z w p).val =
      Sum.elim (fun _ => cosh z * p.val (.inl 0) + sinh z * p.val (.inr 0))
        ![sinh z * p.val (.inl 0) + cosh z * p.val (.inr 0),
          cos w * p.val (.inr 1) - sin w * p.val (.inr 2),
          sin w * p.val (.inr 1) + cos w * p.val (.inr 2)] := rfl

@[simp]
lemma boostRotationLinearMap_zero_zero_apply (p : ComplexVector) :
    boostRotationLinearMap 0 0 p = p := by
  apply ComplexVector.ext
  funext μ
  cases μ with
  | inl i => fin_cases i; simp [boostRotationLinearMap_val]
  | inr i => fin_cases i <;> simp [boostRotationLinearMap_val]

lemma boostRotationLinearMap_add_apply (z w z' w' : ℂ) (p : ComplexVector) :
    boostRotationLinearMap (z + z') (w + w') p =
      boostRotationLinearMap z w (boostRotationLinearMap z' w' p) := by
  apply ComplexVector.ext
  funext μ
  cases μ with
  | inl => simp [boostRotationLinearMap_val, cosh_add, sinh_add]; ring
  | inr i =>
    fin_cases i <;> simp [boostRotationLinearMap_val, cosh_add, sinh_add, cos_add, sin_add] <;> ring

/-- A longitudinal boost and a transverse rotation preserve the complex Minkowski product. -/
lemma minkowskiProduct_boostRotationLinearMap (z w : ℂ) (p q : ComplexVector) :
    minkowskiProduct (boostRotationLinearMap z w p) (boostRotationLinearMap z w q) =
      minkowskiProduct p q := by
  simp [minkowskiProduct_eq_val, boostRotationLinearMap_val, Fin.sum_univ_three]
  linear_combination
    (p.val (.inl 0) * q.val (.inl 0) - p.val (.inr 0) * q.val (.inr 0)) *
      Complex.cosh_sq_sub_sinh_sq z -
    (p.val (.inr 1) * q.val (.inr 1) + p.val (.inr 2) * q.val (.inr 2)) *
      Complex.sin_sq_add_cos_sq w

/-!

## B. Complex Lorentz transformations

-/

/-- A complex Lorentz transformation combining a boost of rapidity `z` along the first
spatial axis with a rotation through an angle `w` about that axis. -/
def boostRotation (z w : ℂ) : complexLorentzGroup :=
  ⟨{ toLinearMap := boostRotationLinearMap z w
     invFun := boostRotationLinearMap (-z) (-w)
     left_inv := fun p => by simp [← boostRotationLinearMap_add_apply]
     right_inv := fun p => by simp [← boostRotationLinearMap_add_apply] },
    minkowskiProduct_boostRotationLinearMap z w⟩

lemma boostRotation_apply (z w : ℂ) (p : ComplexVector) :
    (boostRotation z w).val p = boostRotationLinearMap z w p := rfl

@[simp]
lemma boostRotation_zero_zero : boostRotation 0 0 = 1 := by
  apply Subtype.ext
  exact LinearEquiv.ext boostRotationLinearMap_zero_zero_apply

/-- Successive boosts and rotations about the first axis add rapidities and angles. -/
lemma boostRotation_add (z w z' w' : ℂ) :
    boostRotation (z + z') (w + w') = boostRotation z w * boostRotation z' w' := by
  apply Subtype.ext
  exact LinearEquiv.ext (boostRotationLinearMap_add_apply z w z' w')

/-- An imaginary boost of rapidity `π * I` and a half turn reverse the four-momentum. -/
lemma boostRotation_pi_mul_I_pi_apply (p : ComplexVector) :
    (boostRotation (π * I) π).val p = -p := by
  apply ComplexVector.ext
  have h : (-p).val = -p.val := rfl
  rw [h, boostRotation_apply, boostRotationLinearMap_val, cosh_mul_I, sinh_mul_I]
  funext μ
  cases μ with
  | inl i => fin_cases i; simp
  | inr i => fin_cases i <;> simp

end

end Lorentz.ComplexVector
