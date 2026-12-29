/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.RealPart
/-!

# Imaginary part of a complex Lorentz vector

## i. Overview

The imaginary part of a complex four-momentum is a real Lorentz vector.
Together with the real part it determines the four-momentum uniquely.

## ii. Key results

- `Lorentz.ComplexVector.imaginaryPart` takes the imaginary part of each component.
- `Lorentz.ComplexVector.mem_range_ofReal_iff` identifies vectors with real components.

## iii. Table of contents

- A. Imaginary part of a complex Lorentz vector

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

namespace Lorentz

namespace ComplexVector

/-!

## A. Imaginary part of a complex Lorentz vector

-/

/-- The imaginary part of a complex Lorentz vector. -/
noncomputable def imaginaryPart : ComplexVector →+ Vector 3 where
  toFun p := ⟨fun μ => (p.val μ).im⟩
  map_zero' := rfl
  map_add' _ _ := rfl

variable (p q : ComplexVector)

@[simp]
lemma imaginaryPart_apply (μ : Fin 1 ⊕ Fin 3) : imaginaryPart p μ = (p.val μ).im := rfl

@[simp]
lemma imaginaryPart_ofReal (v : Vector 3) : imaginaryPart (ofReal v) = 0 := rfl

@[simp]
lemma realPart_I_smul : realPart (Complex.I • p) = -imaginaryPart p := by
  apply Vector.ext_of_apply
  intro μ
  simp [val_smul]

@[simp]
lemma imaginaryPart_I_smul : imaginaryPart (Complex.I • p) = realPart p := by
  apply Vector.ext_of_apply
  intro μ
  simp [val_smul]

/-- A complex four-momentum is the sum of its real part and `Complex.I` times its imaginary part. -/
lemma ofReal_realPart_add_I_smul_ofReal_imaginaryPart :
    ofReal (realPart p) + Complex.I • ofReal (imaginaryPart p) = p := by
  apply ComplexVector.ext
  funext μ
  simp only [val_add, val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofReal_val,
    realPart_apply, imaginaryPart_apply, mul_comm Complex.I, Complex.re_add_im]

lemma ext_realPart_imaginaryPart (hr : realPart p = realPart q)
    (hi : imaginaryPart p = imaginaryPart q) : p = q := by
  calc
    p = _ := (ofReal_realPart_add_I_smul_ofReal_imaginaryPart p).symm
    _ = q := by rw [hr, hi, ofReal_realPart_add_I_smul_ofReal_imaginaryPart]

/-- A complex vector comes from a real vector exactly when its imaginary part vanishes. -/
lemma mem_range_ofReal_iff : p ∈ Set.range ofReal ↔ imaginaryPart p = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact imaginaryPart_ofReal v
  · intro h
    exact ⟨realPart p, ext_realPart_imaginaryPart _ _ rfl ((imaginaryPart_ofReal _).trans h.symm)⟩

variable (Λ : LorentzGroup 3)

/-- The transformed complex four-momentum is reconstructed from its separately transformed
real and imaginary parts. -/
lemma lorentzGroupRep_eq_ofReal_add_I_smul_ofReal :
    lorentzGroupRep Λ p = ofReal (Λ • realPart p) + Complex.I • ofReal (Λ • imaginaryPart p) := by
  rw [← lorentzGroupRep_ofReal, ← lorentzGroupRep_ofReal, ← map_smul, ← map_add,
    ofReal_realPart_add_I_smul_ofReal_imaginaryPart]

@[simp]
lemma imaginaryPart_lorentzGroupRep :
    imaginaryPart (lorentzGroupRep Λ p) = Λ • imaginaryPart p := by
  simp [lorentzGroupRep_eq_ofReal_add_I_smul_ofReal]

end ComplexVector

end Lorentz
