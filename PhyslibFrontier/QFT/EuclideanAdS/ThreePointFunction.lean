/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.NormalizedScalarBulkToBoundaryPropagator
public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointCoefficient
/-!

# The holographic three-point function of scalar operators

## i. Overview

Three scalar fields in Euclidean anti-de Sitter space of dimension `d + 1`, with a cubic
interaction of strength `coupling`, give at tree level the three-point function of their dual
boundary operators. It is minus the coupling times the three-point Witten diagram of normalised
bulk-to-boundary propagators, of scaling dimensions `Δ i` and boundary points `y i`.

The normalisation constants of the propagators come out of the integral over anti-de Sitter space.
So the three-point function is the diagram of unnormalised propagators times these constants and
minus the coupling. Where that diagram converges, the three-point function is a product of Gamma
functions divided by powers of the separations of the boundary points. As the third boundary
point goes to infinity, the three-point function, rescaled to stay finite, tends to the same
constants times the diagram with its third operator at infinity.

## ii. Key results

- `EuclideanAdS.threePointFunction` : the three-point function, as a function of the coupling,
  the scaling dimensions and the boundary points.
- `EuclideanAdS.threePointFunction_eq_mul_threePointWittenDiagram` : it is the diagram of
  unnormalised propagators times the normalisation constants and minus the coupling.
- `EuclideanAdS.threePointFunction_eq_div_dist_rpow` : the three-point function in closed form.
- `EuclideanAdS.tendsto_norm_rpow_mul_threePointFunction_cobounded` : its limit as the third
  boundary point goes to infinity.

## iii. Table of contents

- A. The three-point function
- B. The three-point function in closed form
- C. The third operator at infinity

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (11), the normalised propagator,
  equation (18), the three-point amplitude with its sign, and equations (20) and (25), its
  dependence on the boundary points and its coefficient.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {coupling : ℝ} {Δ : Fin 3 → ℝ} {y : Fin 3 → Space d}

/-!

## A. The three-point function

-/

/-- The tree-level three-point function of the boundary operators dual to three scalar fields in
Euclidean anti-de Sitter space, whose cubic interaction term in the action is `coupling` times the
product of the three fields. It is minus the coupling times the integral over anti-de Sitter space
of the product of three normalised bulk-to-boundary propagators, with scaling dimensions `Δ i` and
boundary points `y i`. If the integral diverges Lean returns zero. -/
def threePointFunction (coupling : ℝ) (Δ : Fin 3 → ℝ) (y : Fin 3 → Space d) : ℝ :=
  -coupling * ∫ p, ∏ i, normalizedScalarBulkToBoundaryPropagator (Δ i) (y i) p ∂A.volumeMeasure

lemma threePointFunction_eq (coupling : ℝ) (Δ : Fin 3 → ℝ) (y : Fin 3 → Space d) :
    A.threePointFunction coupling Δ y = -coupling *
      ∫ p, ∏ i, normalizedScalarBulkToBoundaryPropagator (Δ i) (y i) p ∂A.volumeMeasure := rfl

/-- The holographic three-point function of three scalar operators is minus the coupling times
the normalisation constants of the three bulk-to-boundary propagators times the three-point Witten
diagram of unnormalised propagators. -/
lemma threePointFunction_eq_mul_threePointWittenDiagram (coupling : ℝ) (Δ : Fin 3 → ℝ)
    (y : Fin 3 → Space d) :
    A.threePointFunction coupling Δ y =
      -coupling * (∏ i, Gamma (Δ i) / (π ^ (d / 2 : ℝ) * Gamma (Δ i - d / 2))) *
        A.threePointWittenDiagram Δ y := by
  rw [threePointFunction_eq, A.threePointWittenDiagram_eq, mul_assoc]
  simp only [normalizedScalarBulkToBoundaryPropagator_eq, Finset.prod_mul_distrib,
    integral_const_mul]

/-- The holographic three-point function of three scalar operators is unchanged when the
operators, with their scaling dimensions and positions, are permuted. -/
lemma threePointFunction_comp_perm (σ : Equiv.Perm (Fin 3)) :
    A.threePointFunction coupling (Δ ∘ σ) (y ∘ σ) = A.threePointFunction coupling Δ y := by
  rw [threePointFunction_eq, threePointFunction_eq]
  exact congrArg _ <| integral_congr_ae <| ae_of_all _ fun p =>
    Equiv.prod_comp σ fun i => normalizedScalarBulkToBoundaryPropagator (Δ i) (y i) p

/-!

## B. The three-point function in closed form

-/

/-- The holographic three-point function of three scalar operators at distinct boundary points is
minus the coupling times a coefficient built from Gamma functions of the scaling dimensions,
divided by powers of the separations of the points, when each scaling dimension is less than the
sum of the other two and the three together exceed the dimension of the boundary. -/
lemma threePointFunction_eq_div_dist_rpow (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) (hd : d < Δ 0 + Δ 1 + Δ 2) (h₀₁ : y 0 ≠ y 1) (h₀₂ : y 0 ≠ y 2)
    (h₁₂ : y 1 ≠ y 2) :
    A.threePointFunction coupling Δ y =
      -coupling * A.radius ^ (d + 1) *
        (Gamma ((Δ 0 + Δ 1 - Δ 2) / 2) * Gamma ((Δ 1 + Δ 2 - Δ 0) / 2) *
          Gamma ((Δ 2 + Δ 0 - Δ 1) / 2) * Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2)) /
        (2 * π ^ d * (Gamma (Δ 0 - d / 2) * Gamma (Δ 1 - d / 2) * Gamma (Δ 2 - d / 2))) /
        (dist (y 0) (y 1) ^ (Δ 0 + Δ 1 - Δ 2) * dist (y 1) (y 2) ^ (Δ 1 + Δ 2 - Δ 0) *
          dist (y 2) (y 0) ^ (Δ 2 + Δ 0 - Δ 1)) := by
  have hΓ₀ := (Gamma_pos_of_pos (show 0 < Δ 0 by linarith)).ne'
  have hΓ₁ := (Gamma_pos_of_pos (show 0 < Δ 1 by linarith)).ne'
  have hΓ₂ := (Gamma_pos_of_pos (show 0 < Δ 2 by linarith)).ne'
  have hP : π ^ (d / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos pi_pos _).ne'
  have hπ : π ^ d = π ^ (d / 2 : ℝ) * π ^ (d / 2 : ℝ) := by
    rw [← rpow_add pi_pos, add_halves, rpow_natCast]
  rw [A.threePointFunction_eq_mul_threePointWittenDiagram,
    A.threePointWittenDiagram_eq_threePointCoefficient_div_dist_rpow h₀ h₁ h₂ hd h₀₁ h₀₂ h₁₂,
    threePointCoefficient_eq, Fin.prod_univ_three, hπ]
  field_simp

/-!

## C. The third operator at infinity

-/

/-- As the third boundary point `y₂` goes to infinity, with the other two fixed and distinct, the
holographic three-point function times the norm `‖y₂‖` to the power twice the third scaling
dimension tends to minus the coupling times the normalisation constants of the three propagators
times the three-point Witten diagram with its third operator at infinity. If the integrals diverge
Lean returns zero for both. -/
lemma tendsto_norm_rpow_mul_threePointFunction_cobounded {y₀ y₁ : Space d} (hy : y₀ ≠ y₁) :
    Tendsto
      (fun y₂ : Space d => ‖y₂‖ ^ (2 * Δ 2) * A.threePointFunction coupling Δ ![y₀, y₁, y₂])
      (Bornology.cobounded (Space d))
      (𝓝 (-coupling * (∏ i, Gamma (Δ i) / (π ^ (d / 2 : ℝ) * Gamma (Δ i - d / 2))) *
        A.threePointWittenDiagramAtInfinity Δ y₀ y₁)) := by
  refine ((A.tendsto_norm_rpow_mul_threePointWittenDiagram_cobounded (Δ := Δ) hy).const_mul
    (-coupling * ∏ i, Gamma (Δ i) / (π ^ (d / 2 : ℝ) * Gamma (Δ i - d / 2)))).congr fun y₂ => ?_
  rw [A.threePointFunction_eq_mul_threePointWittenDiagram]
  ring

end EuclideanAdS
