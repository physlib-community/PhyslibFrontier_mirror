/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointWittenDiagramAtInfinity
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
and homogeneous under their dilations. Under an inversion of the boundary points in a sphere, each
operator contributes a factor fixed by its scaling dimension.

Together these fix the dependence of the diagram on three distinct boundary points. For each pair
of operators the diagram is divided by the separation of their boundary points, to the power of
the sum of their scaling dimensions minus the third. The coefficient in front is the diagram with
one operator at infinity and the other two at unit separation.

The diagram with its third operator at infinity is also the limit of the diagram as the third
boundary point goes to infinity, once the diagram is rescaled by the power of the distance of that
point from the origin that keeps its propagator finite.

## ii. Key results

- `EuclideanAdS.threePointWittenDiagram` : the diagram, as a function of the scaling dimensions
  and the boundary points.
- `EuclideanAdS.threePointWittenDiagram_add` : its invariance under translations.
- `EuclideanAdS.threePointWittenDiagram_linearIsometryEquiv` : its invariance under rotations.
- `EuclideanAdS.threePointWittenDiagram_smul` : its weight under dilations.
- `EuclideanAdS.threePointWittenDiagram_inversion` : its covariance under inversions.
- `EuclideanAdS.threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_inversion` : the
  inversion that sends the operator at the origin to infinity.
- `EuclideanAdS.threePointWittenDiagram_eq_div_dist_rpow` : its dependence on the separations
  of the boundary points.
- `EuclideanAdS.tendsto_norm_rpow_mul_threePointWittenDiagram_cobounded` : its limit as the third
  boundary point goes to infinity.

## iii. Table of contents

- A. The diagram
- B. Exchange symmetry
- C. Conformal covariance
- D. The conformal three-point form
- E. The third operator at infinity

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (18), the three-point amplitude,
  equations (14) and (21), the inversion of the propagators in it, and equations (20) and (24),
  its dependence on the separations of the boundary points.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Filter
open scoped Topology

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

lemma threePointWittenDiagram_eq (Δ : Fin 3 → ℝ) (y : Fin 3 → Space d) :
    A.threePointWittenDiagram Δ y =
      ∫ p, ∏ i, scalarBulkToBoundaryPropagator (Δ i) (y i) p ∂A.volumeMeasure := rfl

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

/-- Inverting the three boundary points in the unit sphere centred at the origin multiplies the
three-point Witten diagram, for each point, by its norm before the inversion to the power twice its
scaling dimension. -/
lemma threePointWittenDiagram_inversion_zero_one (hy : ∀ i, y i ≠ 0) :
    A.threePointWittenDiagram Δ (fun i => EuclideanGeometry.inversion 0 1 (y i)) =
      (∏ i, (‖y i‖ ^ 2) ^ Δ i) * A.threePointWittenDiagram Δ y := by
  rw [threePointWittenDiagram, threePointWittenDiagram, ← integral_const_mul,
    ← A.integral_comp_inversion_volumeMeasure]
  refine integral_congr_ae ?_
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  rw [Finset.prod_congr rfl fun i _ => scalarBulkToBoundaryPropagator_inversion hp (hy i),
    Finset.prod_mul_distrib]

/-- Inverting the three boundary points in the sphere of centre `c` and radius `R` multiplies the
three-point Witten diagram, for each point, by the ratio of its distance from `c` before the
inversion to `R`, to the power twice its scaling dimension. -/
lemma threePointWittenDiagram_inversion (c : Space d) {R : ℝ} (hR : R ≠ 0)
    (hy : ∀ i, y i ≠ c) :
    A.threePointWittenDiagram Δ (fun i => EuclideanGeometry.inversion c R (y i)) =
      (∏ i, ((dist (y i) c / R) ^ 2) ^ Δ i) * A.threePointWittenDiagram Δ y := by
  have hR2 : 0 < R ^ 2 := by positivity
  have h (i : Fin 3) : EuclideanGeometry.inversion c R (y i) =
      R ^ 2 • EuclideanGeometry.inversion 0 1 (y i - c) + c := by
    ext j
    simp only [EuclideanGeometry.inversion_def, Space.dist_eq_norm, div_pow, sub_zero,
      Space.vadd_apply, PiLp.smul_apply, Space.vsub_apply, Space.sub_apply, Space.zero_apply,
      smul_eq_mul, add_zero, Space.add_apply, Space.smul_apply, one_div]
    ring
  rw [funext h, A.threePointWittenDiagram_add c, A.threePointWittenDiagram_smul hR2,
    A.threePointWittenDiagram_inversion_zero_one fun i => sub_ne_zero.mpr (hy i),
    ← mul_assoc, ← Finset.sum_neg_distrib, Real.rpow_sum_of_pos hR2, ← Finset.prod_mul_distrib]
  simp only [sub_eq_add_neg]
  rw [A.threePointWittenDiagram_add (-c)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Real.rpow_neg hR2.le, ← sub_eq_add_neg, ← Space.dist_eq_norm, div_pow,
    Real.div_rpow (by positivity) hR2.le, inv_mul_eq_div]

/-!

## D. The conformal three-point form

-/

/-- The three-point Witten diagram with its third operator at the origin is, up to powers of the
distances of the other two boundary points from the origin, the diagram with that operator at
infinity and the other two points inverted in the unit sphere. -/
lemma threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_inversion (h₂ : y 2 = 0)
    (h₀ : y 0 ≠ 0) (h₁ : y 1 ≠ 0) :
    A.threePointWittenDiagram Δ y = (‖y 0‖ ^ 2) ^ (-Δ 0) * (‖y 1‖ ^ 2) ^ (-Δ 1) *
      A.threePointWittenDiagramAtInfinity Δ (EuclideanGeometry.inversion 0 1 (y 0))
        (EuclideanGeometry.inversion 0 1 (y 1)) := by
  rw [threePointWittenDiagram, threePointWittenDiagramAtInfinity, ← integral_const_mul,
    ← A.integral_comp_inversion_volumeMeasure]
  refine integral_congr_ae ?_
  filter_upwards [A.ae_volumeMeasure_pos] with p hp
  rw [Fin.prod_univ_three, h₂, scalarBulkToBoundaryPropagator_zero_inversion hp,
    scalarBulkToBoundaryPropagator_apply_inversion hp h₀,
    scalarBulkToBoundaryPropagator_apply_inversion hp h₁]
  ring

/-- The three-point Witten diagram of three distinct boundary points is a product of powers of
their separations, fixed by the scaling dimensions, times the diagram with one operator at
infinity and the other two at unit separation. -/
lemma threePointWittenDiagram_eq_div_dist_rpow {u : Space d} (hu : ‖u‖ = 1) (h₀₁ : y 0 ≠ y 1)
    (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    A.threePointWittenDiagram Δ y = A.threePointWittenDiagramAtInfinity Δ u 0 /
      (dist (y 0) (y 1) ^ (Δ 0 + Δ 1 - Δ 2) * dist (y 1) (y 2) ^ (Δ 1 + Δ 2 - Δ 0) *
        dist (y 2) (y 0) ^ (Δ 2 + Δ 0 - Δ 1)) := by
  have hr : 0 < dist (y 0) (y 1) := dist_pos.mpr h₀₁
  have hs : 0 < dist (y 0) (y 2) := dist_pos.mpr h₀₂
  have ht : 0 < dist (y 1) (y 2) := dist_pos.mpr h₁₂
  have h₀ : y 0 - y 2 ≠ 0 := sub_ne_zero.mpr h₀₂
  have h₁ : y 1 - y 2 ≠ 0 := sub_ne_zero.mpr h₁₂
  have hd : dist (EuclideanGeometry.inversion 0 1 (y 0 - y 2))
      (EuclideanGeometry.inversion 0 1 (y 1 - y 2)) =
      dist (y 0) (y 1) / (dist (y 0) (y 2) * dist (y 1) (y 2)) := by
    rw [EuclideanGeometry.dist_inversion_inversion h₀ h₁]
    simp only [Space.dist_eq_norm, sub_zero, sub_sub_sub_cancel_right]
    ring
  rw [← A.threePointWittenDiagram_sub_apply 2,
    A.threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_inversion (sub_self (y 2))
      h₀ h₁,
    A.threePointWittenDiagramAtInfinity_eq_dist_rpow_mul hu fun h =>
      h₀₁ (sub_left_injective ((EuclideanGeometry.inversion_injective 0 one_ne_zero) h)),
    hd, ← Space.dist_eq_norm, ← Space.dist_eq_norm, dist_comm (y 2) (y 0)]
  simp only [Real.rpow_def_of_pos (pow_pos hs 2), Real.rpow_def_of_pos (pow_pos ht 2),
    Real.rpow_def_of_pos (div_pos hr (mul_pos hs ht)), Real.rpow_def_of_pos hr,
    Real.rpow_def_of_pos hs, Real.rpow_def_of_pos ht, Real.log_pow,
    Real.log_div hr.ne' (mul_pos hs ht).ne', Real.log_mul hs.ne' ht.ne']
  rw [div_eq_mul_inv, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_neg,
    mul_comm (A.threePointWittenDiagramAtInfinity Δ u 0), ← mul_assoc, ← Real.exp_add]
  congr 2
  push_cast
  ring

/-!

## E. The third operator at infinity

-/

/-- The three-point Witten diagram of three distinct boundary points is the diagram with its third
operator at infinity and the other two at the same points, divided by powers of the distances of
those two points from the third. If the integrals diverge Lean returns zero for both diagrams. -/
lemma threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_div_dist_rpow
    (h₀₁ : y 0 ≠ y 1) (h₀₂ : y 0 ≠ y 2) (h₁₂ : y 1 ≠ y 2) :
    A.threePointWittenDiagram Δ y = A.threePointWittenDiagramAtInfinity Δ (y 0) (y 1) /
      (dist (y 1) (y 2) ^ (Δ 1 + Δ 2 - Δ 0) * dist (y 2) (y 0) ^ (Δ 2 + Δ 0 - Δ 1)) := by
  have : Nontrivial (Space d) := ⟨⟨y 0, y 1, h₀₁⟩⟩
  obtain ⟨u, hu⟩ := exists_norm_eq (Space d) zero_le_one
  have hr : 0 < dist (y 0) (y 1) := dist_pos.mpr h₀₁
  rw [A.threePointWittenDiagram_eq_div_dist_rpow hu h₀₁ h₀₂ h₁₂,
    A.threePointWittenDiagramAtInfinity_eq_dist_rpow_mul hu h₀₁,
    show Δ 2 - Δ 0 - Δ 1 = -(Δ 0 + Δ 1 - Δ 2) by ring, Real.rpow_neg hr.le]
  field_simp

/-- As the third boundary point `y₂` goes to infinity, with the other two fixed and distinct, the
three-point Witten diagram times the norm `‖y₂‖` to the power twice the third scaling dimension
tends to the diagram with its third operator at infinity. If the integrals diverge Lean returns
zero for both diagrams. -/
lemma tendsto_norm_rpow_mul_threePointWittenDiagram_cobounded {y₀ y₁ : Space d} (hy : y₀ ≠ y₁) :
    Tendsto (fun y₂ : Space d => ‖y₂‖ ^ (2 * Δ 2) * A.threePointWittenDiagram Δ ![y₀, y₁, y₂])
      (Bornology.cobounded (Space d)) (𝓝 (A.threePointWittenDiagramAtInfinity Δ y₀ y₁)) := by
  have hn := tendsto_norm_cobounded_atTop (E := Space d)
  have hratio (a : Space d) (s : ℝ) : Tendsto (fun y₂ : Space d => (‖y₂‖ / dist a y₂) ^ s)
      (Bornology.cobounded (Space d)) (𝓝 1) := by
    have h : Tendsto (fun y₂ : Space d => dist a y₂ / ‖y₂‖) (Bornology.cobounded (Space d))
        (𝓝 1) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_
        ((tendsto_const_nhds (x := ‖a‖)).div_atTop hn)
      filter_upwards [hn.eventually_gt_atTop 0] with y₂ h₂
      rw [Real.dist_eq, div_sub_one h₂.ne', abs_div, abs_of_pos h₂]
      gcongr
      simpa using abs_dist_sub_le a 0 y₂
    simpa using (h.inv₀ one_ne_zero).rpow_const (p := s) (Or.inl (by simp))
  have hlim := ((hratio y₁ (Δ 1 + Δ 2 - Δ 0)).mul (hratio y₀ (Δ 2 + Δ 0 - Δ 1))).mul_const
    (A.threePointWittenDiagramAtInfinity Δ y₀ y₁)
  rw [mul_one, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [hn.eventually_gt_atTop (max ‖y₀‖ ‖y₁‖)] with y₂ h₂
  have h₀₂ : y₀ ≠ y₂ := fun h => ((le_max_left ‖y₀‖ ‖y₁‖).trans_lt h₂).ne' (h ▸ rfl)
  have h₁₂ : y₁ ≠ y₂ := fun h => ((le_max_right ‖y₀‖ ‖y₁‖).trans_lt h₂).ne' (h ▸ rfl)
  have hp : 0 < ‖y₂‖ := (norm_nonneg y₀).trans_lt ((le_max_left ‖y₀‖ ‖y₁‖).trans_lt h₂)
  have h₀ : 0 < dist y₀ y₂ := dist_pos.mpr h₀₂
  have h₁ : 0 < dist y₁ y₂ := dist_pos.mpr h₁₂
  rw [A.threePointWittenDiagram_eq_threePointWittenDiagramAtInfinity_div_dist_rpow
    (y := ![y₀, y₁, y₂]) hy h₀₂ h₁₂]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [dist_comm y₂ y₀, Real.div_rpow hp.le h₁.le, Real.div_rpow hp.le h₀.le,
    show 2 * Δ 2 = Δ 1 + Δ 2 - Δ 0 + (Δ 2 + Δ 0 - Δ 1) by ring, Real.rpow_add hp]
  field_simp

end EuclideanAdS
