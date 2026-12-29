/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.TwoToTwoKinematics.Basic
public import PhyslibFrontier.Relativity.Tensors.ComplexTensor.Vector.ImaginaryPart
/-!

# Complex scattering kinematics from real and imaginary parts

## i. Overview

Conservation of complex four-momentum holds separately for the real and imaginary parts.
We can therefore build complex scattering kinematics from two sets of real conserved momenta.

## ii. Key results

- `TwoToTwoKinematics.ofRealImaginary` combines the two sets of momenta.
- `TwoToTwoKinematics.mem_range_map_ofReal_iff` characterizes the real kinematics.

## iii. Table of contents

- A. Real and imaginary parts

## iv. References

-/

@[expose] public section

open Lorentz

namespace TwoToTwoKinematics

/-!

## A. Real and imaginary parts

The real and imaginary parts of the four-momenta satisfy separate conservation laws.
Conversely, any two sets of conserved real four-momenta give complex kinematics.

-/

open ComplexVector

variable (P Q : TwoToTwoKinematics (Vector 3)) (Z : TwoToTwoKinematics ComplexVector)

/-- Complex kinematics with prescribed real and imaginary parts of all four momenta. -/
noncomputable def ofRealImaginary : TwoToTwoKinematics ComplexVector where
  momentum i := ofReal (P.momentum i) + Complex.I • ofReal (Q.momentum i)
  sum_momentum := by
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← map_sum, ← map_sum,
      P.sum_momentum, Q.sum_momentum, map_zero, smul_zero, add_zero]

lemma ofRealImaginary_momentum (i : Fin 4) :
    (ofRealImaginary P Q).momentum i =
      ofReal (P.momentum i) + Complex.I • ofReal (Q.momentum i) := rfl

@[simp]
lemma map_realPart_ofRealImaginary : (ofRealImaginary P Q).map realPart = P := by
  apply TwoToTwoKinematics.ext
  funext i
  simp [ofRealImaginary_momentum]

@[simp]
lemma map_imaginaryPart_ofRealImaginary : (ofRealImaginary P Q).map imaginaryPart = Q := by
  apply TwoToTwoKinematics.ext
  funext i
  simp [ofRealImaginary_momentum]

/-- Splitting and recombining the four-momenta recovers the complex scattering kinematics. -/
@[simp]
lemma ofRealImaginary_map_realPart_map_imaginaryPart :
    ofRealImaginary (Z.map realPart) (Z.map imaginaryPart) = Z := by
  apply TwoToTwoKinematics.ext
  funext i
  exact ofReal_realPart_add_I_smul_ofReal_imaginaryPart _

/-- The real slice of complex kinematics consists of momenta with zero imaginary part. -/
lemma mem_range_map_ofReal_iff :
    Z ∈ Set.range (map ofReal : TwoToTwoKinematics (Vector 3) → _) ↔
      ∀ i, imaginaryPart (Z.momentum i) = 0 := by
  simp only [mem_range_map_iff ofReal_injective, mem_range_ofReal_iff]

end TwoToTwoKinematics
