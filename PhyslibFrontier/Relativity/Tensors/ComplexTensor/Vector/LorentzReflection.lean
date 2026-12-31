/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ComplexLorentzGroup
/-!

# Complex Lorentz reflections

## i. Overview

A reflection reverses the component along a non-null normal and fixes its orthogonal
hyperplane. For scattering we want to align one momentum at a time while leaving previously
aligned orthogonal directions fixed. This uses the full complex Lorentz group, not just
its identity component.

## ii. Key results

- `Lorentz.ComplexVector.lorentzReflection` defines the reflection.
- `Lorentz.ComplexVector.lorentzReflection_sub_apply` relates momenta of equal square
  with non-null difference.

## iii. Table of contents

- A. Reflection in a hyperplane
- B. Aligning two four-vectors

## iv. References

-/

@[expose] public section

namespace Lorentz.ComplexVector

noncomputable section

/-!

## A. Reflection in a hyperplane

-/

variable {n p q : ComplexVector}

/-- Reflection in the hyperplane orthogonal to a non-null complex four-vector. -/
def lorentzReflection (hn : minkowskiProduct n n ≠ 0) : complexLorentzGroup := by
  let f := (2 / minkowskiProduct n n) • minkowskiProduct n
  have hf : f n = 2 := div_mul_cancel₀ _ hn
  refine ⟨Module.reflection hf, fun x y => ?_⟩
  simp only [Module.reflection_apply, f, LinearMap.smul_apply, smul_eq_mul, map_sub,
    LinearMap.sub_apply, map_smul, minkowskiProduct_symm x n]
  field_simp
  ring

lemma lorentzReflection_apply (hn : minkowskiProduct n n ≠ 0) (x : ComplexVector) :
    (lorentzReflection hn).val x =
      x - (2 / minkowskiProduct n n * minkowskiProduct n x) • n := rfl

/-- A Lorentz reflection reverses its normal. -/
@[simp]
lemma lorentzReflection_apply_self (hn : minkowskiProduct n n ≠ 0) :
    (lorentzReflection hn).val n = -n := by
  rw [lorentzReflection_apply, div_mul_cancel₀ _ hn, two_smul]
  abel

/-- A Lorentz reflection fixes every four-vector orthogonal to its normal. -/
lemma lorentzReflection_apply_of_minkowskiProduct_eq_zero (hn : minkowskiProduct n n ≠ 0)
    (hx : minkowskiProduct n p = 0) : (lorentzReflection hn).val p = p := by
  simp [lorentzReflection_apply, hx]

/-!

## B. Aligning two four-vectors

-/

/-- Reflection normal to the non-null difference of two four-vectors of equal Minkowski
square takes the first to the second. -/
lemma lorentzReflection_sub_apply (he : minkowskiProduct p p = minkowskiProduct q q)
    (hd : minkowskiProduct (p - q) (p - q) ≠ 0) : (lorentzReflection hd).val p = q := by
  have h : 2 / minkowskiProduct (p - q) (p - q) * minkowskiProduct (p - q) p = 1 := by
    field_simp
    simp only [map_sub, LinearMap.sub_apply, he, minkowskiProduct_symm q p]
    ring
  rw [lorentzReflection_apply, h, one_smul, sub_sub_cancel]

end

end Lorentz.ComplexVector
