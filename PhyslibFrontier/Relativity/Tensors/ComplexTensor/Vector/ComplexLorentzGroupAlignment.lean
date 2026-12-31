/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.LorentzReflection
/-!

# Aligning complex four-momenta

## i. Overview

When comparing scattering configurations we need to align a pair of four-momenta
without moving previously aligned orthogonal directions. We allow transformations
in the full complex Lorentz group.

## ii. Key results

- `Lorentz.ComplexVector.exists_complexLorentzGroup_apply_eq_of_minkowskiProduct_eq`
  aligns two vectors of equal nonzero Minkowski square.

## iii. Table of contents

- A. Alignment at fixed Minkowski square

## iv. References

-/

@[expose] public section

namespace Lorentz.ComplexVector

/-!

## A. Alignment at fixed Minkowski square

-/

variable {p q : ComplexVector}

/-- Two complex four-vectors of equal nonzero Minkowski square are related by a complex
Lorentz transformation fixing every vector orthogonal to both. -/
lemma exists_complexLorentzGroup_apply_eq_of_minkowskiProduct_eq
    (hp : minkowskiProduct p p ≠ 0) (he : minkowskiProduct p p = minkowskiProduct q q) :
    ∃ L : complexLorentzGroup, L.val p = q ∧
      ∀ x, minkowskiProduct p x = 0 → minkowskiProduct q x = 0 → L.val x = x := by
  by_cases hd : minkowskiProduct (p - q) (p - q) = 0
  · have hs : minkowskiProduct (p - -q) (p - -q) ≠ 0 := by
      intro h
      simp only [map_sub, LinearMap.sub_apply, map_neg, LinearMap.neg_apply] at h hd
      apply hp
      linear_combination (h + hd + 2 * he) / 4
    have hq : minkowskiProduct q q ≠ 0 := he ▸ hp
    refine ⟨lorentzReflection hq * lorentzReflection hs, ?_, fun x hx hy => ?_⟩
    · have e : minkowskiProduct p p = minkowskiProduct (-q) (-q) := by simp [he]
      simp only [Subgroup.coe_mul, mul_apply_eq_comp, lorentzReflection_sub_apply e hs,
        map_neg, lorentzReflection_apply_self, neg_neg]
    · have h : minkowskiProduct (p - -q) x = 0 := by simp [hx, hy]
      rw [Subgroup.coe_mul, mul_apply_eq_comp,
        lorentzReflection_apply_of_minkowskiProduct_eq_zero hs h,
        lorentzReflection_apply_of_minkowskiProduct_eq_zero hq hy]
  · refine ⟨lorentzReflection hd, lorentzReflection_sub_apply he hd, fun x hx hy => ?_⟩
    exact lorentzReflection_apply_of_minkowskiProduct_eq_zero hd (by simp [hx, hy])

end Lorentz.ComplexVector
