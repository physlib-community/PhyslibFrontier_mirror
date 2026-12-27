/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.MinkowskiProduct
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# Momentum spaces with a Minkowski product

## i. Overview

The invariants of a scattering process are Minkowski products of four-momenta. The four-momenta of
real particles are real Lorentz vectors. Analytic continuation of the amplitudes needs complex
ones. In this module we define what the two have in common, a symmetric bilinear form on the space
of four-momenta. This lets a result about invariants be stated once for both.

## ii. Key results

- `HasMinkowskiProduct` : a space of four-momenta with its Minkowski product.
- `HasMinkowskiProduct.minkowskiForm_vector_apply` : for real Lorentz vectors it is Physlib's
  `minkowskiProduct`.
- `HasMinkowskiProduct.minkowskiForm_complexVector_apply` : for complex Lorentz vectors it is
  `ComplexVector.minkowskiProduct`.

## iii. Table of contents

- A. Momentum spaces
- B. Real Lorentz vectors
- C. Complex Lorentz vectors

## iv. References

* Wikipedia contributors, Minkowski space, section Mathematical structure, subsection Minkowski
  metric, the Minkowski product as a symmetric bilinear form.
  <https://en.wikipedia.org/wiki/Minkowski_space#Minkowski_metric>. [ref: wikipedia_minkowski_space]

-/

@[expose] public section

open Lorentz Lorentz.Vector

/-!

## A. Momentum spaces

-/

/-- A space `V` of four-momenta together with its Minkowski product, a symmetric bilinear form
with values in the scalars `R`. -/
class HasMinkowskiProduct (V : Type*) (R : outParam Type*) [CommRing R] [AddCommGroup V]
    [Module R V] where
  /-- The Minkowski product of two four-momenta. -/
  minkowskiForm : LinearMap.BilinForm R V
  /-- The Minkowski product does not depend on the order of the two four-momenta. -/
  isSymm_minkowskiForm : minkowskiForm.IsSymm

namespace HasMinkowskiProduct

/-!

## B. Real Lorentz vectors

-/

noncomputable instance {d : ℕ} : HasMinkowskiProduct (Lorentz.Vector d) ℝ where
  minkowskiForm := Lorentz.Vector.minkowskiProduct.toLinearMap₁₂
  isSymm_minkowskiForm := ⟨Lorentz.Vector.minkowskiProduct_symm⟩

/-- The Minkowski product of real four-momenta is Physlib's `minkowskiProduct`. -/
@[simp]
lemma minkowskiForm_vector_apply {d : ℕ} (p q : Lorentz.Vector d) :
    minkowskiForm p q = ⟪p, q⟫ₘ := rfl

/-!

## C. Complex Lorentz vectors

-/

noncomputable instance : HasMinkowskiProduct Lorentz.ComplexVector ℂ where
  minkowskiForm := Lorentz.ComplexVector.minkowskiProduct
  isSymm_minkowskiForm := ⟨Lorentz.ComplexVector.minkowskiProduct_symm⟩

/-- The Minkowski product of complex four-momenta is `ComplexVector.minkowskiProduct`. -/
@[simp]
lemma minkowskiForm_complexVector_apply (p q : Lorentz.ComplexVector) :
    minkowskiForm p q = Lorentz.ComplexVector.minkowskiProduct p q := rfl

end HasMinkowskiProduct
