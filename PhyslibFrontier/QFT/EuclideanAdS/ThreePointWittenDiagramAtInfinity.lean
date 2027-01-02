/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagator
public import PhyslibFrontier.QFT.EuclideanAdS.VolumeMeasure
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
/-!

# The three-point Witten diagram with one operator at infinity

## i. Overview

The three-point Witten diagram of a cubic scalar interaction in Euclidean anti-de Sitter space of
dimension `d + 1` simplifies when one of its three boundary operators is sent to the boundary
point at infinity. The bulk-to-boundary propagator of that operator, of scaling dimension `Δ 2`,
is rescaled to stay finite and becomes the power `z ^ Δ 2` of the radial coordinate `z` of the
bulk vertex. The other two operators keep their propagators, with scaling dimensions `Δ 0` and
`Δ 1` and boundary points `y₀` and `y₁`. We leave out the coupling, the sign and the
normalisation constants of the propagators.

The translations, rotations and dilations of the boundary keep the point at infinity fixed. They
make this diagram a power of the separation of `y₀` and `y₁`, times its value at unit separation.
That value is the coefficient of the three-point function.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagramAtInfinity` : the diagram, as a function of the scaling
  dimensions and the two boundary points.
- `EuclideanAdS.threePointWittenDiagramAtInfinity_smul` : its weight under dilations.
- `EuclideanAdS.threePointWittenDiagramAtInfinity_eq_dist_rpow_mul` : its dependence on the
  separation of the two boundary points.

## iii. Table of contents

- A. The diagram
- B. Exchange symmetry
- C. Covariance under translations, rotations and dilations
- D. Dependence on the separation

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (21), the three-point amplitude after the
  inversion, and equation (22), its dependence on the separation.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {y₀ y₁ : Space d}

/-!

## A. The diagram

-/

/-- The tree-level three-point Witten diagram of a cubic scalar interaction in Euclidean
anti-de Sitter space with its third operator at the boundary point at infinity, without its
coupling and sign. It is the integral over anti-de Sitter space of the unnormalised
bulk-to-boundary propagators of scaling dimensions `Δ 0` and `Δ 1` from the boundary points `y₀`
and `y₁`, times the radial coordinate to the power of the third scaling dimension `Δ 2`. If the
integral diverges Lean returns zero. -/
def threePointWittenDiagramAtInfinity (Δ : Fin 3 → ℝ) (y₀ y₁ : Space d) : ℝ :=
  ∫ p, scalarBulkToBoundaryPropagator (Δ 0) y₀ p * scalarBulkToBoundaryPropagator (Δ 1) y₁ p *
    p.1 ^ Δ 2 ∂A.volumeMeasure

lemma threePointWittenDiagramAtInfinity_eq (Δ : Fin 3 → ℝ) (y₀ y₁ : Space d) :
    A.threePointWittenDiagramAtInfinity Δ y₀ y₁ =
      ∫ p, scalarBulkToBoundaryPropagator (Δ 0) y₀ p * scalarBulkToBoundaryPropagator (Δ 1) y₁ p *
        p.1 ^ Δ 2 ∂A.volumeMeasure := rfl

/-- The three-point Witten diagram with its third operator at infinity is the flat integral, over
the region of positive radial coordinate, of its two bulk-to-boundary propagators and the power of
the radial coordinate, weighted by the volume element of the Poincaré metric. -/
lemma threePointWittenDiagramAtInfinity_eq_setIntegral (Δ : Fin 3 → ℝ) (y₀ y₁ : Space d) :
    A.threePointWittenDiagramAtInfinity Δ y₀ y₁ = ∫ p in {p : ℝ × Space d | 0 < p.1},
      (A.radius / p.1) ^ (d + 1) * (scalarBulkToBoundaryPropagator (Δ 0) y₀ p *
        scalarBulkToBoundaryPropagator (Δ 1) y₁ p * p.1 ^ Δ 2) :=
  A.integral_volumeMeasure _

/-- The three-point Witten diagram with its third operator at infinity, without its coupling and
sign, is not negative. -/
lemma threePointWittenDiagramAtInfinity_nonneg (Δ : Fin 3 → ℝ) (y₀ y₁ : Space d) :
    0 ≤ A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  refine integral_nonneg_of_ae ?_
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  exact mul_nonneg (mul_nonneg (scalarBulkToBoundaryPropagator_pos (x := p.2) hp).le
    (scalarBulkToBoundaryPropagator_pos (x := p.2) hp).le) (Real.rpow_nonneg hp.le _)

/-!

## B. Exchange symmetry

-/

/-- The three-point Witten diagram with its third operator at infinity is unchanged when the other
two operators, with their scaling dimensions and positions, are exchanged. -/
lemma threePointWittenDiagramAtInfinity_comp_swap :
    A.threePointWittenDiagramAtInfinity (Δ ∘ Equiv.swap 0 1) y₁ y₀ =
      A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  rw [threePointWittenDiagramAtInfinity, threePointWittenDiagramAtInfinity]
  refine integral_congr_ae <| ae_of_all _ fun p => ?_
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (show (2 : Fin 3) ≠ 0 by decide)
      (show (2 : Fin 3) ≠ 1 by decide),
    mul_comm (scalarBulkToBoundaryPropagator (Δ 1) y₁ p)]

/-!

## C. Covariance under translations, rotations and dilations

-/

/-- The three-point Witten diagram with its third operator at infinity is invariant under a common
translation of the other two boundary points. -/
lemma threePointWittenDiagramAtInfinity_add (a : Space d) :
    A.threePointWittenDiagramAtInfinity Δ (y₀ + a) (y₁ + a) =
      A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  rw [threePointWittenDiagramAtInfinity, threePointWittenDiagramAtInfinity]
  refine ((A.measurePreserving_volumeMeasure_add a).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight a)).measurableEmbedding
    _).symm.trans (integral_congr_ae <| ae_of_all _ fun p => ?_)
  simp only [scalarBulkToBoundaryPropagator_add]

/-- The three-point Witten diagram with its third operator at infinity depends on the other two
boundary points only through their separation. -/
lemma threePointWittenDiagramAtInfinity_sub_zero :
    A.threePointWittenDiagramAtInfinity Δ (y₀ - y₁) 0 =
      A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  simpa only [sub_eq_add_neg, add_neg_cancel] using
    A.threePointWittenDiagramAtInfinity_add (Δ := Δ) (y₀ := y₀) (y₁ := y₁) (-y₁)

/-- The three-point Witten diagram with its third operator at infinity is invariant under a common
rotation or reflection of the other two boundary points. -/
lemma threePointWittenDiagramAtInfinity_linearIsometryEquiv (R : Space d ≃ₗᵢ[ℝ] Space d) :
    A.threePointWittenDiagramAtInfinity Δ (R y₀) (R y₁) =
      A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  rw [threePointWittenDiagramAtInfinity, threePointWittenDiagramAtInfinity]
  refine ((A.measurePreserving_volumeMeasure_linearIsometryEquiv R).integral_comp
    ((MeasurableEquiv.refl ℝ).prodCongr R.toHomeomorph.toMeasurableEquiv).measurableEmbedding
    _).symm.trans (integral_congr_ae <| ae_of_all _ fun p => ?_)
  simp only [scalarBulkToBoundaryPropagator_linearIsometryEquiv]

/-- Under a common rescaling of its two boundary points, the three-point Witten diagram with its
third operator at infinity has weight the third scaling dimension minus the other two. -/
lemma threePointWittenDiagramAtInfinity_smul {c : ℝ} (hc : 0 < c) :
    A.threePointWittenDiagramAtInfinity Δ (c • y₀) (c • y₁) =
      c ^ (Δ 2 - Δ 0 - Δ 1) * A.threePointWittenDiagramAtInfinity Δ y₀ y₁ := by
  rw [threePointWittenDiagramAtInfinity, threePointWittenDiagramAtInfinity, ← integral_const_mul]
  refine ((A.measurePreserving_volumeMeasure_smul hc).integral_comp
    (MeasurableEquiv.smul₀ c hc.ne').measurableEmbedding _).symm.trans (integral_congr_ae ?_)
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  rw [scalarBulkToBoundaryPropagator_smul hc hp.le, scalarBulkToBoundaryPropagator_smul hc hp.le,
    Prod.smul_fst, smul_eq_mul, Real.mul_rpow hc.le hp.le, sub_eq_add_neg, sub_eq_add_neg,
    Real.rpow_add hc, Real.rpow_add hc]
  ring

/-!

## D. Dependence on the separation

-/

/-- The three-point Witten diagram with its third operator at infinity and its second at the
origin depends on the position of the first only through its distance from the origin. -/
lemma threePointWittenDiagramAtInfinity_zero_of_norm_eq {u v : Space d} (h : ‖u‖ = ‖v‖) :
    A.threePointWittenDiagramAtInfinity Δ u 0 = A.threePointWittenDiagramAtInfinity Δ v 0 := by
  have hR := A.threePointWittenDiagramAtInfinity_linearIsometryEquiv (Δ := Δ) (y₀ := u) (y₁ := 0)
    (ℝ ∙ (u - v))ᗮ.reflection
  rw [Submodule.reflection_sub h, map_zero] at hR
  exact hR.symm

/-- The three-point Witten diagram with its third operator at infinity is a power of the
separation of the other two boundary points times the diagram at unit separation. -/
lemma threePointWittenDiagramAtInfinity_eq_dist_rpow_mul {u : Space d} (hu : ‖u‖ = 1)
    (hy : y₀ ≠ y₁) :
    A.threePointWittenDiagramAtInfinity Δ y₀ y₁ =
      dist y₀ y₁ ^ (Δ 2 - Δ 0 - Δ 1) * A.threePointWittenDiagramAtInfinity Δ u 0 := by
  have hr : 0 < ‖y₀ - y₁‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have hn : ‖‖y₀ - y₁‖⁻¹ • (y₀ - y₁)‖ = ‖u‖ := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hr.ne', hu]
  have hs := A.threePointWittenDiagramAtInfinity_smul (Δ := Δ)
    (y₀ := ‖y₀ - y₁‖⁻¹ • (y₀ - y₁)) (y₁ := 0) hr
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, smul_zero,
    A.threePointWittenDiagramAtInfinity_sub_zero,
    A.threePointWittenDiagramAtInfinity_zero_of_norm_eq hn] at hs
  rw [hs, Space.dist_eq_norm]

end EuclideanAdS
