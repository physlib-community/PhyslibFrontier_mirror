/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.Basic
/-!

# Real part of a complex Lorentz vector

## i. Overview

Taking the real part component by component preserves addition of four-momenta.

## ii. Key results

- `Lorentz.ComplexVector.realPart` takes the real part of each component.
- `Lorentz.ComplexVector.realPart_ofReal` recovers the original real vector.

## iii. Table of contents

- A. Real part of a complex Lorentz vector

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

namespace Lorentz

namespace ComplexVector

/-!

## A. Real part of a complex Lorentz vector

-/

/-- The real part of a complex Lorentz vector. -/
noncomputable def realPart : ComplexVector →+ Vector 3 where
  toFun p := ⟨fun μ => (p.val μ).re⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (p q : ComplexVector)

@[simp]
lemma realPart_apply (μ : Fin 1 ⊕ Fin 3) : realPart p μ = (p.val μ).re := rfl

@[simp]
lemma realPart_ofReal (v : Vector 3) : realPart (ofReal v) = v := rfl

@[simp]
lemma realPart_lorentzGroupRep (Λ : LorentzGroup 3) :
    realPart (lorentzGroupRep Λ p) = Λ • realPart p := by
  apply Vector.ext_of_apply
  intro μ
  simp [lorentzGroupRep_eq_sum, Vector.smul_eq_sum]

end ComplexVector

end Lorentz
