/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ImaginaryPart
public import Physlib.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# The Minkowski product of complex Lorentz vectors

## i. Overview

The invariants of a scattering process are Minkowski products of four-momenta. To continue them
analytically, we need the Minkowski product of complex four-momenta. In this module we define it
by the same formula as for real vectors, with the mostly minus metric. It is linear in both
vectors, without a complex conjugation, so it is a polynomial in the components.

On real vectors it is the real Minkowski product, and Lorentz transformations preserve it.

## ii. Key results

- `Lorentz.ComplexVector.minkowskiProduct` : the Minkowski product of complex Lorentz vectors.
- `Lorentz.ComplexVector.minkowskiProduct_eq_val` : the Minkowski product in components.
- `Lorentz.ComplexVector.minkowskiProduct_lorentzGroupRep` : the Minkowski product is Lorentz
  invariant.
- `Lorentz.ComplexVector.minkowskiProduct_ofReal` : on real vectors it is the real Minkowski
  product.

## iii. Table of contents

- A. The Minkowski product
- B. Lorentz invariance
- C. Real Lorentz vectors
- D. Real and imaginary parts

## iv. References

* Wikipedia contributors, Minkowski space, section Mathematical structure, subsection Minkowski
  metric, for the Minkowski product of real vectors, which is extended here to complex vectors.
  <https://en.wikipedia.org/wiki/Minkowski_space#Minkowski_metric>. [ref: wikipedia_minkowski_space]

-/

@[expose] public section

open Lorentz.Vector

namespace Lorentz

namespace ComplexVector

open Matrix

/-!

## A. The Minkowski product

-/

/-- The Minkowski product of complex Lorentz vectors, with the mostly minus metric. It is linear in
both vectors, without a complex conjugation. -/
noncomputable def minkowskiProduct : ComplexVector →ₗ[ℂ] ComplexVector →ₗ[ℂ] ℂ :=
  (Matrix.toLinearMap₂' ℂ (minkowskiMatrix.map Complex.ofRealHom)).compl₁₂
    toFin13ℂEquiv.toLinearMap toFin13ℂEquiv.toLinearMap

/-- The Minkowski product of complex Lorentz vectors is given by the matrix of the Minkowski metric,
with no complex conjugation. -/
lemma minkowskiProduct_eq_dotProduct (p q : ComplexVector) :
    minkowskiProduct p q = p.val ⬝ᵥ minkowskiMatrix.map Complex.ofRealHom *ᵥ q.val := by
  rw [minkowskiProduct, LinearMap.compl₁₂_apply, Matrix.toLinearMap₂'_apply']
  rfl

/-- The Minkowski product of complex Lorentz vectors is the product of the time components minus the
products of the spatial components. -/
lemma minkowskiProduct_eq_val (p q : ComplexVector) :
    minkowskiProduct p q =
      p.val (Sum.inl 0) * q.val (Sum.inl 0) - ∑ i, p.val (Sum.inr i) * q.val (Sum.inr i) := by
  rw [minkowskiProduct_eq_dotProduct]
  simp [minkowskiMatrix.as_diagonal, dotProduct, mulVec_diagonal, Matrix.diagonal_map,
    sub_eq_add_neg]

/-- The Minkowski product of complex Lorentz vectors is symmetric. -/
lemma minkowskiProduct_symm (p q : ComplexVector) :
    minkowskiProduct p q = minkowskiProduct q p := by
  simp only [minkowskiProduct_eq_val, mul_comm]

/-- The Minkowski square of a complex Lorentz vector does not change when the vector is
reversed. -/
lemma minkowskiProduct_neg_neg (p : ComplexVector) :
    minkowskiProduct (-p) (-p) = minkowskiProduct p p := by
  rw [LinearMap.map_neg₂, map_neg, neg_neg]

/-- The Minkowski square of a sum of two complex Lorentz vectors is the sum of their squares plus
twice their Minkowski product. -/
lemma minkowskiProduct_add_add_self (p q : ComplexVector) :
    minkowskiProduct (p + q) (p + q) =
      minkowskiProduct p p + 2 * minkowskiProduct p q + minkowskiProduct q q := by
  rw [LinearMap.map_add₂, map_add, map_add, minkowskiProduct_symm q p]
  ring

/-- Subtracting from a complex Lorentz vector `v` its projection `α • P` along `P` leaves a
vector Minkowski-orthogonal to `P`. -/
lemma minkowskiProduct_sub_smul_eq_zero {v P : ComplexVector} {α : ℂ}
    (h : minkowskiProduct v P = α * minkowskiProduct P P) :
    minkowskiProduct (v - α • P) P = 0 := by
  rw [LinearMap.map_sub₂, LinearMap.map_smul₂, h, smul_eq_mul, sub_self]

/-- The Minkowski square of a complex Lorentz vector after subtracting its projection `α • P`
along `P` is reduced by the square of that projection. -/
lemma minkowskiProduct_sub_smul_self {v P : ComplexVector} {α : ℂ}
    (h : minkowskiProduct v P = α * minkowskiProduct P P) :
    minkowskiProduct (v - α • P) (v - α • P) =
      minkowskiProduct v v - α ^ 2 * minkowskiProduct P P := by
  rw [map_sub, map_smul, minkowskiProduct_sub_smul_eq_zero h, _root_.smul_zero, sub_zero,
    LinearMap.map_sub₂, LinearMap.map_smul₂, minkowskiProduct_symm P, h, smul_eq_mul]
  ring

/-!

## B. Lorentz invariance

-/

/-- A Lorentz transformation preserves the Minkowski product of complex Lorentz vectors. -/
@[simp]
lemma minkowskiProduct_lorentzGroupRep (Λ : LorentzGroup 3) (p q : ComplexVector) :
    minkowskiProduct (lorentzGroupRep Λ p) (lorentzGroupRep Λ q) = minkowskiProduct p q := by
  have h (v : ComplexVector) :
      (lorentzGroupRep Λ v).val = LorentzGroup.toComplex Λ *ᵥ v.val := rfl
  rw [minkowskiProduct_eq_dotProduct, h, h, ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec,
    mulVec_mulVec,
    LorentzGroup.toComplex_transpose_mul_minkowskiMatrix_mul_self, minkowskiProduct_eq_dotProduct]

/-!

## C. Real Lorentz vectors

-/

/-- The Minkowski product of real Lorentz vectors does not change when they are regarded as complex
ones. -/
@[simp]
lemma minkowskiProduct_ofReal (p q : Vector 3) :
    minkowskiProduct (ofReal p) (ofReal q) = ⟪p, q⟫ₘ := by
  rw [minkowskiProduct_eq_val, Vector.minkowskiProduct_toCoord]
  simp

/-!

## D. Real and imaginary parts

The imaginary parts contribute with a minus sign to the real part of the product because
neither vector is conjugated.

-/

variable (p q : ComplexVector)

/-- The real part of the complex Minkowski product is the Minkowski product of the real
parts minus the Minkowski product of the imaginary parts. -/
lemma minkowskiProduct_re :
    (minkowskiProduct p q).re =
      ⟪realPart p, realPart q⟫ₘ - ⟪imaginaryPart p, imaginaryPart q⟫ₘ := by
  simp only [minkowskiProduct_eq_val, Vector.minkowskiProduct_toCoord,
    realPart_apply, imaginaryPart_apply,
    Complex.sub_re, Complex.re_sum, Complex.mul_re, Finset.sum_sub_distrib]
  ring

/-- The imaginary part of the complex Minkowski product sums the real Minkowski products
pairing the real part of each vector with the imaginary part of the other. -/
lemma minkowskiProduct_im :
    (minkowskiProduct p q).im =
      ⟪realPart p, imaginaryPart q⟫ₘ + ⟪imaginaryPart p, realPart q⟫ₘ := by
  simp only [minkowskiProduct_eq_val, Vector.minkowskiProduct_toCoord,
    realPart_apply, imaginaryPart_apply,
    Complex.sub_im, Complex.im_sum, Complex.mul_im, Finset.sum_add_distrib]
  ring

/-- The imaginary part of a four-momentum’s Minkowski square is twice the Minkowski
product of its real and imaginary parts. -/
lemma minkowskiProduct_self_im :
    (minkowskiProduct p p).im = 2 * ⟪realPart p, imaginaryPart p⟫ₘ := by
  rw [minkowskiProduct_im, Vector.minkowskiProduct_symm (imaginaryPart p), two_mul]

/-- A four-momentum has real Minkowski square exactly when its real and imaginary parts
are Minkowski-orthogonal. -/
lemma minkowskiProduct_self_im_eq_zero_iff :
    (minkowskiProduct p p).im = 0 ↔ ⟪realPart p, imaginaryPart p⟫ₘ = 0 := by
  simp [minkowskiProduct_self_im]

/-- A four-momentum has a prescribed real Minkowski square exactly when its real and
imaginary parts are Minkowski-orthogonal and the Minkowski square of the real part minus
that of the imaginary part equals the prescribed value. -/
lemma minkowskiProduct_self_eq_ofReal_iff (s : ℝ) :
    minkowskiProduct p p = (s : ℂ) ↔
      ⟪realPart p, realPart p⟫ₘ - ⟪imaginaryPart p, imaginaryPart p⟫ₘ = s ∧
        ⟪realPart p, imaginaryPart p⟫ₘ = 0 := by
  rw [Complex.ext_iff, Complex.ofReal_re, Complex.ofReal_im, minkowskiProduct_re,
    minkowskiProduct_self_im_eq_zero_iff]

end ComplexVector

end Lorentz
