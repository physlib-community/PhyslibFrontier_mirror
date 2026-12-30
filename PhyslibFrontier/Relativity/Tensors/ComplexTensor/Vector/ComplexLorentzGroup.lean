/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.MinkowskiProduct
/-!

# The complex Lorentz group

## i. Overview

For complex four-momenta the mass shell is defined by a bilinear form, not a Hermitian form.
We take the full group of complex linear transformations preserving that form, without a
restriction on the determinant.

## ii. Key results

- `Lorentz.ComplexVector.complexLorentzGroup` is the full complex Lorentz group.

## iii. Table of contents

- A. Transformations preserving the Minkowski product

## iv. References

-/

@[expose] public section

namespace Lorentz.ComplexVector

noncomputable section

/-!

## A. Transformations preserving the Minkowski product

-/

/-- The full complex Lorentz group acting on four-vectors in three spatial dimensions. -/
def complexLorentzGroup : Subgroup (ComplexVector ≃ₗ[ℂ] ComplexVector) where
  carrier := {L | ∀ p q, minkowskiProduct (L p) (L q) = minkowskiProduct p q}
  one_mem' _ _ := rfl
  mul_mem' {L M} hL hM p q := (hL (M p) (M q)).trans (hM p q)
  inv_mem' {L} hL p q := by
    simpa using (hL (L.symm p) (L.symm q)).symm

lemma mem_complexLorentzGroup_iff (L : ComplexVector ≃ₗ[ℂ] ComplexVector) :
    L ∈ complexLorentzGroup ↔ ∀ p q, minkowskiProduct (L p) (L q) = minkowskiProduct p q :=
  Iff.rfl

@[simp]
lemma minkowskiProduct_complexLorentzGroup_apply (L : complexLorentzGroup) (p q : ComplexVector) :
    minkowskiProduct (L.val p) (L.val q) = minkowskiProduct p q := L.property p q

/-- Moving a complex Lorentz transformation across the Minkowski product inverts it. -/
lemma minkowskiProduct_complexLorentzGroup_inv_apply (M : complexLorentzGroup)
    (u v : ComplexVector) : minkowskiProduct ((M⁻¹).val u) v = minkowskiProduct u (M.val v) := by
  simpa using (minkowskiProduct_complexLorentzGroup_apply M (M.val.symm u) v).symm

end

end Lorentz.ComplexVector
