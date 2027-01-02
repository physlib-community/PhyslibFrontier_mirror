/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.MasslessBoxFunction
public import PhyslibFrontier.QFT.EuclideanAdS.BoundaryReflection
public import PhyslibFrontier.QFT.EuclideanAdS.BulkToBoundaryPropagator
/-!

# The four-point contact Witten diagram in Euclidean AdS₄

## i. Overview

The tree-level four-point contact diagram of a scalar with interaction `λφ⁴/4!` integrates
four bulk-to-boundary propagators against the volume element factor `1 / X 3 ^ 4` of Euclidean
AdS₄ with unit radius, where `X` is the bulk point and `X 3` its last coordinate. We leave out
the coupling factor `-λ`. For boundary scaling dimension `Δ = 1` the powers of `X 3` cancel,
and the method of images turns the diagram into half the flat-space massless box integral with
its external points on the boundary. Feynman parametrisation of the box integral then writes
the diagram as an integral over three Feynman parameters. Rescaling these parameters shows
that the diagram is a function of the two conformal cross-ratios of the boundary positions,
the massless box function, divided by a product of two squared distances. For distinct
boundary positions the diagram converges and is positive, like the box integral.

## ii. Key results

- `EuclideanAdS.contactDiagram_one_eq_masslessBoxIntegral_div_two` relates the diagram to
  the box integral.
- `EuclideanAdS.contactDiagram_one_eq_integral_feynmanParameterOctant` is the Feynman
  parameter representation of the diagram.
- `EuclideanAdS.contactDiagram_one_eq_masslessBoxFunction_div` is its dependence on the two
  conformal cross-ratios.
- `EuclideanAdS.integrableOn_contactDiagramIntegrand_one` and
  `EuclideanAdS.contactDiagram_one_pos` are the convergence and the positivity of the diagram
  for distinct boundary positions.

## iii. Table of contents

- A. The contact diagram
- B. The flat-space box integral
- C. The Feynman parameter representation
- D. The dependence on the two conformal cross-ratios
- E. Convergence for distinct boundary positions

## iv. References

* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 4.1.1, equation
  (4.1), and equations (4.2) to (4.5) for the parametric representation and the dependence
  on the cross-ratios.
  <https://ar5iv.labs.arxiv.org/html/2201.09626#S4.SS1>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real FeynmanParametrisation

namespace EuclideanAdS

/-!

## A. The contact diagram

-/

/-- The integrand of the four-point contact Witten diagram of Euclidean AdS₄ with boundary
scaling dimension `Δ`. It is the product of the four bulk-to-boundary propagators times the
volume element factor `1 / X 3 ^ 4`, where `X 3` is the last coordinate of the bulk point
`X`. -/
def contactDiagramIntegrand (Δ : ℝ) (y : Fin 4 → Space 3) (X : Space 4) : ℝ :=
  (∏ i, bulkToBoundaryPropagator Δ (y i) X) / X 3 ^ 4

/-- The tree-level four-point contact Witten diagram of Euclidean AdS₄ with boundary scaling
dimension `Δ`, without its coupling factor. If the integral diverges Lean returns zero. -/
def contactDiagram (Δ : ℝ) (y : Fin 4 → Space 3) : ℝ :=
  ∫ X in upperHalfSpace, contactDiagramIntegrand Δ y X

/-!

## B. The flat-space box integral

-/

/-- In the bulk of Euclidean AdS₄ the integrand of the four-point contact Witten diagram with
boundary scaling dimension one equals the flat-space massless box integrand with its external
points on the boundary. -/
lemma contactDiagramIntegrand_one_eq_masslessBoxIntegrand {X : Space 4}
    (hX : X ∈ upperHalfSpace) (y : Fin 4 → Space 3) :
    contactDiagramIntegrand 1 y X = masslessBoxIntegrand (fun i => boundaryPoint (y i)) X := by
  have h : X 3 ^ 4 ≠ 0 := pow_ne_zero _ (ne_of_gt hX)
  simp only [contactDiagramIntegrand, bulkToBoundaryPropagator_one, div_eq_mul_inv (X 3),
    Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    masslessBoxIntegrand_eq_prod_inv]
  rw [mul_div_cancel_left₀ _ h]

/-- Without its coupling factor, the four-point contact Witten diagram of Euclidean AdS₄ with
boundary scaling dimension one is half the flat-space massless box integral with its external
points on the boundary of AdS₄. If the external points are such that the integrals diverge,
Lean returns zero for both. -/
lemma contactDiagram_one_eq_masslessBoxIntegral_div_two (y : Fin 4 → Space 3) :
    contactDiagram 1 y = masslessBoxIntegral (fun i => boundaryPoint (y i)) / 2 := by
  set p := fun i => boundaryPoint (y i)
  have himage : ∫⁻ X, ENNReal.ofReal (masslessBoxIntegrand p X) =
      2 * ∫⁻ X in upperHalfSpace, ENNReal.ofReal (masslessBoxIntegrand p X) :=
    lintegral_eq_two_mul_setLIntegral_upperHalfSpace fun X => congrArg ENNReal.ofReal <|
      masslessBoxIntegrand_linearIsometryEquiv_apply boundaryReflection
        (fun i => boundaryReflection_boundaryPoint (y i)) X
  rw [contactDiagram, setIntegral_congr_fun measurableSet_upperHalfSpace
      fun X hX => contactDiagramIntegrand_one_eq_masslessBoxIntegrand hX y,
    masslessBoxIntegral_eq_toReal_lintegral, himage,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (masslessBoxIntegrand_nonneg p))
      (measurable_masslessBoxIntegrand p).aestronglyMeasurable,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat, mul_div_cancel_left₀ _ two_ne_zero]

/-!

## C. The Feynman parameter representation

-/

/-- Without its coupling factor, the four-point contact Witten diagram of Euclidean AdS₄ with
boundary scaling dimension one and distinct boundary positions is `π ^ 2 / 2` times the
integral over positive Feynman parameters of the inverse square of the second Symanzik
polynomial of the massless box integral with its external points on the boundary. -/
lemma contactDiagram_one_eq_integral_feynmanParameterOctant {y : Fin 4 → Space 3}
    (hy : Function.Injective y) :
    contactDiagram 1 y = π ^ 2 / 2 * ∫ a in feynmanParameterOctant,
      (masslessBoxSecondSymanzikPolynomial (fun i => boundaryPoint (y i)) a ^ 2)⁻¹ := by
  rw [contactDiagram_one_eq_masslessBoxIntegral_div_two,
    masslessBoxIntegral_eq_integral_feynmanParameterOctant
      (p := fun i => boundaryPoint (y i)) (boundaryPoint_injective.comp hy)]
  ring

/-!

## D. The dependence on the two conformal cross-ratios

-/

/-- Without its coupling factor, the four-point contact Witten diagram of Euclidean AdS₄ with
boundary scaling dimension one and distinct boundary positions is `π ^ 2 / 2` times the
massless box function of the two conformal cross-ratios of the boundary positions, divided by
the product of the squared distances between the first and third and between the second and
fourth boundary positions. -/
lemma contactDiagram_one_eq_masslessBoxFunction_div {y : Fin 4 → Space 3}
    (hy : Function.Injective y) :
    contactDiagram 1 y =
      π ^ 2 / 2 * masslessBoxFunction (Space.conformalCrossRatio (y 0) (y 1) (y 2) (y 3))
        (Space.conformalCrossRatio (y 0) (y 3) (y 2) (y 1)) /
          (‖y 0 - y 2‖ ^ 2 * ‖y 1 - y 3‖ ^ 2) := by
  rw [contactDiagram_one_eq_masslessBoxIntegral_div_two,
    masslessBoxIntegral_eq_masslessBoxFunction_div
      (p := fun i => boundaryPoint (y i)) (boundaryPoint_injective.comp hy)]
  simp only [Space.conformalCrossRatio_map_of_isometry isometry_boundaryPoint,
    norm_boundaryPoint_sub_boundaryPoint]
  ring

/-!

## E. Convergence for distinct boundary positions

-/

/-- The four-point contact Witten diagram of Euclidean AdS₄ with boundary scaling dimension
one and distinct boundary positions converges. -/
lemma integrableOn_contactDiagramIntegrand_one {y : Fin 4 → Space 3}
    (hy : Function.Injective y) :
    IntegrableOn (contactDiagramIntegrand 1 y) upperHalfSpace :=
  (integrable_masslessBoxIntegrand (p := fun i => boundaryPoint (y i))
    (boundaryPoint_injective.comp hy)).integrableOn.congr_fun
      (fun _ hX => (contactDiagramIntegrand_one_eq_masslessBoxIntegrand hX y).symm)
      measurableSet_upperHalfSpace

/-- Without its coupling factor, the four-point contact Witten diagram of Euclidean AdS₄ with
boundary scaling dimension one and distinct boundary positions is positive. -/
lemma contactDiagram_one_pos {y : Fin 4 → Space 3} (hy : Function.Injective y) :
    0 < contactDiagram 1 y := by
  rw [contactDiagram_one_eq_masslessBoxIntegral_div_two]
  exact half_pos (masslessBoxIntegral_pos (p := fun i => boundaryPoint (y i))
    (boundaryPoint_injective.comp hy))

end EuclideanAdS
