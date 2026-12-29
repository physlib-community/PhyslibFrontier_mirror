/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ComplexLorentzGroup
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
/-!

# Embedding the real Lorentz group in the complex Lorentz group

## i. Overview

A real Lorentz transformation acts by the same matrix on the real and imaginary parts of
four-momentum. Its restriction to real momenta determines the original transformation.

## ii. Key results

- `LorentzGroup.toComplexLorentzGroup` extends real Lorentz transformations.

## iii. Table of contents

- A. Real Lorentz transformations

## iv. References

-/

@[expose] public section

namespace LorentzGroup

open Lorentz Lorentz.ComplexVector

noncomputable section

/-!

## A. Real Lorentz transformations

-/

/-- The complex linear extension of the real Lorentz action. -/
def toComplexLorentzGroup : LorentzGroup 3 →* complexLorentzGroup where
  toFun Λ := ⟨LinearMap.GeneralLinearGroup.toLinearEquiv (lorentzGroupRep.asGroupHom Λ),
    minkowskiProduct_lorentzGroupRep Λ⟩
  map_one' := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro p
    exact DFunLike.congr_fun (map_one lorentzGroupRep) p
  map_mul' Λ Γ := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro p
    exact DFunLike.congr_fun (map_mul lorentzGroupRep Λ Γ) p

variable (Λ : LorentzGroup 3) (p : ComplexVector)

@[simp]
lemma toComplexLorentzGroup_apply :
    (toComplexLorentzGroup Λ).val p = lorentzGroupRep Λ p := rfl

/-- Distinct real Lorentz transformations have distinct complex extensions. -/
lemma toComplexLorentzGroup_injective : Function.Injective toComplexLorentzGroup := by
  intro Λ Γ h
  have he (v : Vector 3) : Λ • v = Γ • v := by
    apply ofReal_injective
    rw [← lorentzGroupRep_ofReal, ← lorentzGroupRep_ofReal, ← toComplexLorentzGroup_apply,
      h, toComplexLorentzGroup_apply]
  apply Subtype.ext
  ext μ ν
  have hv := congrArg (fun v : Vector 3 => v μ) (he ⟨Pi.single ν 1⟩)
  simpa [Vector.smul_eq_sum, Pi.single_apply] using hv

end

end LorentzGroup
