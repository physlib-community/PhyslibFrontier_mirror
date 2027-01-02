/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagator
public import PhyslibFrontier.QFT.EuclideanAdS.VolumeMeasure
/-!

# The three-point Witten diagram

## i. Overview

A cubic interaction of three scalar fields in Euclidean anti-de Sitter space of dimension `d + 1`
gives, at tree level, the three-point function of the dual boundary operators. Its Witten diagram
joins the three boundary points `y i` to one bulk vertex by bulk-to-boundary propagators of
scaling dimensions `Δ i`, and integrates the vertex over anti-de Sitter space. We leave out the
coupling, the sign and the normalisation constants of the propagators.

The isometries of anti-de Sitter space act on the boundary as conformal maps. They make the
diagram depend only on the separations of the boundary points, invariant under their rotations,
and homogeneous under their dilations.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagram` : the diagram, as a function of the scaling dimensions
  and the boundary points.
- `EuclideanAdS.threePointWittenDiagram_add` : its invariance under translations.
- `EuclideanAdS.threePointWittenDiagram_linearIsometryEquiv` : its invariance under rotations.
- `EuclideanAdS.threePointWittenDiagram_smul` : its weight under dilations.

## iii. Table of contents

- A. The diagram
- B. Exchange symmetry
- C. Conformal covariance

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (18), the three-point amplitude.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {y : Fin 3 → Space d}

/-!

## A. The diagram

-/

/-- The tree-level three-point Witten diagram of a cubic scalar interaction in Euclidean
anti-de Sitter space, without its coupling and sign. It is the integral over anti-de Sitter space
of the product of three unnormalised bulk-to-boundary propagators, with scaling dimensions `Δ i`
and boundary points `y i`. If the integral diverges Lean returns zero. -/
def threePointWittenDiagram (Δ : Fin 3 → ℝ) (y : Fin 3 → Space d) : ℝ :=
  ∫ p, ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p ∂A.volumeMeasure

/-- The three-point Witten diagram is the flat integral, over the region of positive radial
coordinate, of the three bulk-to-boundary propagators weighted by the volume element of the
Poincaré metric. -/
lemma threePointWittenDiagram_eq_setIntegral (Δ : Fin 3 → ℝ) (y : Fin 3 → Space d) :
    A.threePointWittenDiagram Δ y = ∫ p in {p : ℝ × Space d | 0 < p.1},
      (A.radius / p.1) ^ (d + 1) * ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p :=
  A.integral_volumeMeasure _

/-- The three-point Witten diagram, without its coupling and sign, is not negative. -/
lemma threePointWittenDiagram_nonneg (Δ : Fin 3 → ℝ) (y : Fin 3 → Space d) :
    0 ≤ A.threePointWittenDiagram Δ y := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  exact Finset.prod_nonneg fun i _ => (scalarBulkToBoundaryPropagator_pos (x := p.2) hp).le

/-!

## B. Exchange symmetry

-/

/-- The three-point Witten diagram is unchanged when the three boundary operators, with their
scaling dimensions and positions, are permuted. -/
lemma threePointWittenDiagram_comp_perm (σ : Equiv.Perm (Fin 3)) :
    A.threePointWittenDiagram (Δ ∘ σ) (y ∘ σ) = A.threePointWittenDiagram Δ y := by
  rw [threePointWittenDiagram, threePointWittenDiagram]
  exact integral_congr_ae <| ae_of_all _ fun p =>
    Equiv.prod_comp σ fun i => scalarBulkToBoundaryPropagator (Δ i) (y i) p

/-!

## C. Conformal covariance

-/

/-- The three-point Witten diagram is invariant under a common translation of the three boundary
points. -/
lemma threePointWittenDiagram_add (a : Space d) :
    A.threePointWittenDiagram Δ (fun i => y i + a) = A.threePointWittenDiagram Δ y := by
  rw [threePointWittenDiagram, threePointWittenDiagram]
  refine ((A.measurePreserving_volumeMeasure_add a).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight a)).measurableEmbedding
    _).symm.trans
    (integral_congr_ae <| ae_of_all _ fun p => Finset.prod_congr rfl fun i _ => ?_)
  exact scalarBulkToBoundaryPropagator_add a

/-- The three-point Witten diagram depends on the boundary points only through their separations
from any one of them. -/
lemma threePointWittenDiagram_sub_apply (j : Fin 3) :
    A.threePointWittenDiagram Δ (fun i => y i - y j) = A.threePointWittenDiagram Δ y := by
  simpa only [sub_eq_add_neg] using A.threePointWittenDiagram_add (Δ := Δ) (y := y) (-y j)

/-- The three-point Witten diagram is invariant under a common rotation or reflection of the
three boundary points. -/
lemma threePointWittenDiagram_linearIsometryEquiv (R : Space d ≃ₗᵢ[ℝ] Space d) :
    A.threePointWittenDiagram Δ (fun i => R (y i)) = A.threePointWittenDiagram Δ y := by
  rw [threePointWittenDiagram, threePointWittenDiagram]
  refine ((A.measurePreserving_volumeMeasure_linearIsometryEquiv R).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr R.toHomeomorph.toMeasurableEquiv).measurableEmbedding
    _).symm.trans
    (integral_congr_ae <| ae_of_all _ fun p => Finset.prod_congr rfl fun i _ => ?_)
  exact scalarBulkToBoundaryPropagator_linearIsometryEquiv R

/-- Under a common rescaling of the three boundary points the three-point Witten diagram has
weight minus the sum of the three scaling dimensions. -/
lemma threePointWittenDiagram_smul {c : ℝ} (hc : 0 < c) :
    A.threePointWittenDiagram Δ (fun i => c • y i) =
      c ^ (-∑ i, Δ i) * A.threePointWittenDiagram Δ y := by
  rw [threePointWittenDiagram, threePointWittenDiagram, ← integral_const_mul]
  refine ((A.measurePreserving_volumeMeasure_smul hc).integral_comp
    (MeasurableEquiv.smul₀ c hc.ne').measurableEmbedding _).symm.trans (integral_congr_ae ?_)
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  rw [Finset.prod_congr rfl fun i _ => scalarBulkToBoundaryPropagator_smul hc hp.le,
    Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hc, Finset.sum_neg_distrib]

end EuclideanAdS
