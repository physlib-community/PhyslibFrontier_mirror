/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointCoefficient
/-!

# Convergence of the three-point Witten diagram

## i. Overview

The three-point Witten diagram of a cubic scalar interaction in Euclidean anti-de Sitter space of
dimension `d + 1` is an integral over the bulk vertex of three bulk-to-boundary propagators, of
scaling dimensions `Δ i`. For three distinct boundary points the integral converges when each
scaling dimension is less than the sum of the other two and the three together exceed `d`. The
diagram, without its coupling and sign, is then positive. This matters because only a convergent
diagram is a finite three-point function of the boundary theory, equal to its coefficient divided
by powers of the separations of the boundary points. Lean gives a divergent integral the value
zero, which has no physical meaning.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagram_pos` : the diagram is positive.
- `EuclideanAdS.integrable_prod_scalarBulkToBoundaryPropagator` : the diagram converges.

## iii. Table of contents

- A. Positivity and convergence

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (18), the three-point amplitude, and
  equation (25), its coefficient.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {y : Fin 3 → Space d}

/-!

## A. Positivity and convergence

-/

/-- The three-point Witten diagram of three distinct boundary points, without its coupling and
sign, is positive when each scaling dimension is less than the sum of the other two and the three
together exceed the dimension of the boundary. -/
lemma threePointWittenDiagram_pos (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (h₀₁ : y 0 ≠ y 1) (h₀₂ : y 0 ≠ y 2)
    (h₁₂ : y 1 ≠ y 2) : 0 < A.threePointWittenDiagram Δ y := by
  rw [A.threePointWittenDiagram_eq_threePointCoefficient_div_dist_rpow h₀ h₁ h₂ hd h₀₁ h₀₂ h₁₂]
  exact div_pos (A.threePointCoefficient_pos h₀ h₁ h₂ hd) (mul_pos (mul_pos
    (rpow_pos_of_pos (dist_pos.mpr h₀₁) _) (rpow_pos_of_pos (dist_pos.mpr h₁₂) _))
    (rpow_pos_of_pos (dist_pos.mpr h₀₂.symm) _))

/-- The integral over anti-de Sitter space in the three-point Witten diagram of three distinct
boundary points converges, when each scaling dimension is less than the sum of the other two and
the three together exceed the dimension of the boundary. -/
lemma integrable_prod_scalarBulkToBoundaryPropagator (h₀ : Δ 0 < Δ 1 + Δ 2)
    (h₁ : Δ 1 < Δ 2 + Δ 0) (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (h₀₁ : y 0 ≠ y 1)
    (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    Integrable (fun p => ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p) A.volumeMeasure := by
  have h := (A.threePointWittenDiagram_pos h₀ h₁ h₂ hd h₀₁ h₀₂ h₁₂).ne'
  rw [A.threePointWittenDiagram_eq] at h
  exact .of_integral_ne_zero h

end EuclideanAdS
