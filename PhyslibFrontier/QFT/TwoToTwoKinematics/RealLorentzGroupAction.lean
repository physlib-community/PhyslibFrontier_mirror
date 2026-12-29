/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.ComplexLorentzGroupAction
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ToComplexLorentzGroup
/-!

# Real changes of frame for complex scattering momenta

## i. Overview

A real Lorentz transformation acts separately on the real and imaginary parts of each
external four-momentum. It preserves the complex mass shell and the Mandelstam invariants.

## ii. Key results

- `TwoToTwoKinematics.lorentzGroup_smul_map_ofReal` relates real and complex kinematics.
- `TwoToTwoKinematics.lorentzGroup_smul_ofRealImaginary` gives the transformation of both parts.

## iii. Table of contents

- A. Real changes of frame

## iv. References

-/

@[expose] public section

namespace TwoToTwoKinematics

open Lorentz Lorentz.ComplexVector LorentzGroup

noncomputable section

/-!

## A. Real changes of frame

-/

/-- Real Lorentz transformations act on complex scattering momenta through their
complex linear extensions. -/
instance : MulAction (LorentzGroup 3) (TwoToTwoKinematics ComplexVector) :=
  MulAction.compHom _ toComplexLorentzGroup

variable (Z : TwoToTwoKinematics ComplexVector)
variable {c : SpeedOfLight} {m : Fin 4 → ℝ}
variable (Λ : LorentzGroup 3) (P Q : TwoToTwoKinematics (Vector 3))

lemma toComplexLorentzGroup_smul : toComplexLorentzGroup Λ • Z = Λ • Z := rfl

@[simp]
lemma momentum_lorentzGroup_smul_complexVector (i : Fin 4) :
    (Λ • Z).momentum i = lorentzGroupRep Λ (Z.momentum i) := rfl

/-- Embedding real momenta commutes with a change of frame. -/
@[simp]
lemma lorentzGroup_smul_map_ofReal : Λ • P.map ofReal = (Λ • P).map ofReal := by
  apply TwoToTwoKinematics.ext
  funext i
  simp

@[simp]
lemma map_realPart_lorentzGroup_smul : (Λ • Z).map realPart = Λ • Z.map realPart := by
  apply TwoToTwoKinematics.ext
  funext i
  simp

@[simp]
lemma map_imaginaryPart_lorentzGroup_smul :
    (Λ • Z).map imaginaryPart = Λ • Z.map imaginaryPart := by
  apply TwoToTwoKinematics.ext
  funext i
  simp

/-- A real change of frame can be applied to the real and imaginary parts of the scattering
momenta before recombining them. -/
lemma lorentzGroup_smul_ofRealImaginary :
    Λ • ofRealImaginary P Q = ofRealImaginary (Λ • P) (Λ • Q) := by
  apply TwoToTwoKinematics.ext
  funext i
  simp [ofRealImaginary_momentum]

@[simp]
lemma mandelstam_lorentzGroup_smul_complexVector (i j : Fin 4) :
    (Λ • Z).mandelstam i j = Z.mandelstam i j :=
  mandelstam_complexLorentzGroup_smul (toComplexLorentzGroup Λ) Z i j

@[simp]
lemma isOnShell_lorentzGroup_smul_complexVector_iff : (Λ • Z).IsOnShell c m ↔ Z.IsOnShell c m :=
  isOnShell_complexLorentzGroup_smul_iff (toComplexLorentzGroup Λ) Z

end

end TwoToTwoKinematics
