/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.Basic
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

end ComplexVector

end Lorentz
