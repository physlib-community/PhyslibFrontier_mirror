/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundaryPropagatorBoundaryIntegral
public import Mathlib.MeasureTheory.Integral.PeakFunction
/-!

# The normalised scalar bulk-to-boundary propagator

## i. Overview

In Euclidean anti-de Sitter space of dimension `d + 1`, a scalar field of scaling dimension `Δ`
behaves near the boundary as `z ^ (d − Δ)` times its boundary value. Here `z` is the radial
coordinate. The bulk-to-boundary propagator that builds the field from its boundary value is
`(z / (z² + ‖x − y‖²))^Δ` times the constant `Γ(Δ) / (π ^ (d/2) Γ(Δ − d/2))`. This file defines
the propagator with that constant.

The constant is fixed by the integral of the propagator over the boundary position `x` of the bulk
point. With the constant, that integral is exactly `z ^ (d − Δ)` when `Δ > d/2`. As `z` goes to
zero, `z ^ (Δ − d)` times the propagator then tends to a delta function on the boundary, at the
boundary point `y`. We show this on integrable functions that are continuous at `y`, and on
bounded continuous functions. The normalised propagator still solves the Klein–Gordon equation.

For `Δ > d/2` the normalised propagator is also integrable over the boundary point `y`. It is
bounded in `y` at fixed `z > 0`, and at one bulk point it is at most a constant, independent of
`y`, times its value at another bulk point. So the propagator times a function of `y` is
integrable over `y` when the function is integrable, or bounded and measurable. If that product is
integrable at one bulk point it is integrable at all of them. These integrals build the field in
the bulk from its boundary value.

## ii. Key results

- `EuclideanAdS.normalizedScalarBulkToBoundaryPropagator` : the normalised propagator.
- `EuclideanAdS.integral_normalizedScalarBulkToBoundaryPropagator` : its integral over the
  boundary.
- `EuclideanAdS.tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul` : it tends
  to a delta function on the boundary.
- `EuclideanAdS.normalizedScalarBulkToBoundaryPropagator_le_rpow_mul` : its comparison at two bulk
  points, uniform in the boundary point.
- `EuclideanAdS.integrable_normalizedScalarBulkToBoundaryPropagator_mul` : it is integrable over
  the boundary point against an integrable function.
- `EuclideanAdS.integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff` : that integrability
  does not depend on the bulk point.
- `EuclideanAdS.laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_sub_mul_eq_zero` : its
  Klein–Gordon equation.

## iii. Table of contents

- A. The normalised propagator
- B. The integral over the boundary
- C. The delta function on the boundary
- D. The Klein–Gordon equation

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (11), the propagator with its
  normalisation constant, and (12), its behaviour near the boundary.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Filter
open scoped Topology

namespace EuclideanAdS

variable {d : ℕ}

/-!

## A. The normalised propagator

-/

/-- The normalised bulk-to-boundary propagator of scaling dimension `Δ`, from the boundary point
`y` to a bulk point, in any boundary dimension `d`. It is the unnormalised propagator times
`Γ(Δ) / (π ^ (d/2) Γ(Δ − d/2))`. For `Δ > d/2` this constant makes the integral of the propagator
over the boundary position of the bulk point equal to the radial coordinate to the power `d − Δ`.
The first component of the bulk point is its radial coordinate and the second is its boundary
position. -/
def normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) (p : ℝ × Space d) : ℝ :=
  Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y p

variable {Δ z : ℝ} {x y : Space d}

lemma normalizedScalarBulkToBoundaryPropagator_eq (Δ : ℝ) (y : Space d) (p : ℝ × Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ y p =
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y p :=
  rfl

/-- The normalised bulk-to-boundary propagator is positive in the bulk, when the scaling dimension
exceeds half the dimension of the boundary. -/
lemma normalizedScalarBulkToBoundaryPropagator_pos (hΔ : d / 2 < Δ) (hz : 0 < z) :
    0 < normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq]
  exact mul_pos (div_pos (Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hΔ))
    (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ))))
    (scalarBulkToBoundaryPropagator_pos hz)

/-- The normalised bulk-to-boundary propagator is unchanged when the boundary point and the
boundary position of the bulk point are exchanged. -/
lemma normalizedScalarBulkToBoundaryPropagator_comm (Δ : ℝ) (y : Space d) (z : ℝ) (x : Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ y (z, x) =
      normalizedScalarBulkToBoundaryPropagator Δ x (z, y) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_comm,
    normalizedScalarBulkToBoundaryPropagator_eq]

/-- The normalised bulk-to-boundary propagator is unchanged when the bulk and boundary points are
translated together. -/
lemma normalizedScalarBulkToBoundaryPropagator_add (a : Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ (y + a) (z, x + a) =
      normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_add,
    normalizedScalarBulkToBoundaryPropagator_eq]

/-- The normalised bulk-to-boundary propagator is unchanged when the bulk and boundary points are
rotated or reflected together. -/
lemma normalizedScalarBulkToBoundaryPropagator_linearIsometryEquiv (R : Space d ≃ₗᵢ[ℝ] Space d) :
    normalizedScalarBulkToBoundaryPropagator Δ (R y) (z, R x) =
      normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq,
    scalarBulkToBoundaryPropagator_linearIsometryEquiv, normalizedScalarBulkToBoundaryPropagator_eq]

/-- Under a common rescaling of the bulk and boundary points the normalised bulk-to-boundary
propagator has weight minus the scaling dimension `Δ`. -/
lemma normalizedScalarBulkToBoundaryPropagator_smul {c : ℝ} {p : ℝ × Space d} (hc : 0 < c)
    (hz : 0 ≤ p.1) :
    normalizedScalarBulkToBoundaryPropagator Δ (c • y) (c • p) =
      c ^ (-Δ) * normalizedScalarBulkToBoundaryPropagator Δ y p := by
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_smul hc hz,
    mul_left_comm, normalizedScalarBulkToBoundaryPropagator_eq]

@[fun_prop]
lemma measurable_normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d) :
    Measurable (normalizedScalarBulkToBoundaryPropagator Δ y) :=
  (measurable_scalarBulkToBoundaryPropagator Δ y).const_mul _

@[fun_prop]
lemma measurable_normalizedScalarBulkToBoundaryPropagator_left (Δ : ℝ) (p : ℝ × Space d) :
    Measurable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p := by
  obtain ⟨z, x⟩ := p
  simp only [normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x]
  fun_prop

/-- The normalised bulk-to-boundary propagator is continuous in the bulk point, at positive
radial coordinate. -/
lemma continuousAt_normalizedScalarBulkToBoundaryPropagator (Δ : ℝ) (y : Space d)
    {p : ℝ × Space d} (hz : 0 < p.1) :
    ContinuousAt (normalizedScalarBulkToBoundaryPropagator Δ y) p := by
  have h : normalizedScalarBulkToBoundaryPropagator Δ y = fun q =>
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y q :=
    funext (normalizedScalarBulkToBoundaryPropagator_eq Δ y)
  rw [h]
  exact continuousAt_const.mul (continuousAt_scalarBulkToBoundaryPropagator Δ y hz)

/-- The normalised bulk-to-boundary propagator is at most its normalisation constant times the
radial coordinate of the bulk point to the power minus the scaling dimension, when the scaling
dimension exceeds half the dimension of the boundary. -/
lemma normalizedScalarBulkToBoundaryPropagator_le_mul_rpow_neg (hΔ : d / 2 < Δ) (hz : 0 < z) :
    normalizedScalarBulkToBoundaryPropagator Δ y (z, x) ≤
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * z ^ (-Δ) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  rw [normalizedScalarBulkToBoundaryPropagator_eq]
  exact mul_le_mul_of_nonneg_left (scalarBulkToBoundaryPropagator_le_rpow_neg hΔ₀.le hz)
    (div_nonneg (Gamma_pos_of_pos hΔ₀).le
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le))

/-- The normalised bulk-to-boundary propagator at one bulk point is at most a constant times the
normalised propagator from the same boundary point at another bulk point, when the scaling
dimension exceeds half the dimension of the boundary, and the constant is the same for every
boundary point. -/
lemma normalizedScalarBulkToBoundaryPropagator_le_rpow_mul {z' : ℝ} {x' : Space d}
    (hΔ : d / 2 < Δ) (hz : 0 < z) (hz' : 0 < z') :
    normalizedScalarBulkToBoundaryPropagator Δ y (z', x') ≤
      (2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z')) ^ Δ *
        normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  rw [normalizedScalarBulkToBoundaryPropagator_eq, normalizedScalarBulkToBoundaryPropagator_eq,
    mul_left_comm]
  exact mul_le_mul_of_nonneg_left (scalarBulkToBoundaryPropagator_le_rpow_mul hΔ₀.le hz hz')
    (div_nonneg (Gamma_pos_of_pos hΔ₀).le
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le))

/-!

## B. The integral over the boundary

-/

/-- The integral of the normalised bulk-to-boundary propagator over the boundary position of the
bulk point is the radial coordinate to the power of the boundary dimension minus the scaling
dimension, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma integral_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d)
    (hz : 0 < z) :
    ∫ x, normalizedScalarBulkToBoundaryPropagator Δ y (z, x) = z ^ (d - Δ) := by
  have hΓ := (Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hΔ)).ne'
  have hc : π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2) ≠ 0 :=
    (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ))).ne'
  simp only [normalizedScalarBulkToBoundaryPropagator_eq]
  rw [integral_const_mul, integral_scalarBulkToBoundaryPropagator hΔ y hz, ← mul_assoc,
    div_mul_div_comm, mul_comm (Gamma Δ), div_self (mul_ne_zero hc hΓ), one_mul]

/-- The normalised bulk-to-boundary propagator at fixed positive radial coordinate is integrable
over the boundary position of the bulk point, when the scaling dimension exceeds half the
dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d)
    (hz : 0 < z) : Integrable fun x => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
  (integrable_scalarBulkToBoundaryPropagator hΔ y hz).const_mul _

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate is
integrable over the boundary point, when the scaling dimension exceeds half the dimension of the
boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_left (hΔ : d / 2 < Δ) (x : Space d)
    (hz : 0 < z) : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) := by
  simpa only [normalizedScalarBulkToBoundaryPropagator_comm Δ _ z x] using
    integrable_normalizedScalarBulkToBoundaryPropagator hΔ x hz

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate,
times an integrable function of the boundary point, is integrable over the boundary point, when
the scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hf : Integrable f) (x : Space d) (hz : 0 < z) :
    Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y :=
  hf.bdd_mul (c := Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * z ^ (-Δ))
    (measurable_normalizedScalarBulkToBoundaryPropagator_left Δ (z, x)).aestronglyMeasurable
    (ae_of_all _ fun y => by
      rw [norm_of_nonneg (normalizedScalarBulkToBoundaryPropagator_pos hΔ hz).le]
      exact normalizedScalarBulkToBoundaryPropagator_le_mul_rpow_neg hΔ hz)

/-- The normalised bulk-to-boundary propagator to a bulk point of positive radial coordinate,
times a bounded measurable function of the boundary point, is integrable over the boundary point,
when the scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_mul_of_bounded (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} {C : ℝ} (hf : AEStronglyMeasurable f) (hC : ∀ y, |f y| ≤ C) (x : Space d)
    (hz : 0 < z) :
    Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f y :=
  (integrable_normalizedScalarBulkToBoundaryPropagator_left hΔ x hz).mul_bdd hf (ae_of_all _ hC)

/-- The normalised bulk-to-boundary propagator times a function of the boundary point is
integrable over the boundary point at one bulk point exactly when it is at any other, when the
scaling dimension exceeds half the dimension of the boundary. -/
lemma integrable_normalizedScalarBulkToBoundaryPropagator_mul_iff (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} {p q : ℝ × Space d} (hp : 0 < p.1) (hq : 0 < q.1) :
    Integrable (fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * f y) ↔
      Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y q * f y := by
  have key {p q : ℝ × Space d} (hp : 0 < p.1) (hq : 0 < q.1)
      (h : Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y p * f y) :
      Integrable fun y => normalizedScalarBulkToBoundaryPropagator Δ y q * f y := by
    obtain ⟨z, x⟩ := p
    obtain ⟨z', x'⟩ := q
    have hK (y : Space d) : 0 < normalizedScalarBulkToBoundaryPropagator Δ y (z, x) :=
      normalizedScalarBulkToBoundaryPropagator_pos hΔ hp
    have hK' (y : Space d) : 0 < normalizedScalarBulkToBoundaryPropagator Δ y (z', x') :=
      normalizedScalarBulkToBoundaryPropagator_pos hΔ hq
    refine (h.bdd_mul (c := (2 * (z ^ 2 + z' ^ 2 + ‖x - x'‖ ^ 2) / (z * z')) ^ Δ)
      (f := fun y => normalizedScalarBulkToBoundaryPropagator Δ y (z', x') /
        normalizedScalarBulkToBoundaryPropagator Δ y (z, x))
      (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun y => ?_)).congr
      (ae_of_all _ fun y => ?_)
    · rw [norm_of_nonneg (div_pos (hK' y) (hK y)).le, div_le_iff₀ (hK y)]
      exact normalizedScalarBulkToBoundaryPropagator_le_rpow_mul hΔ hp hq
    · dsimp only
      rw [← mul_assoc, div_mul_cancel₀ _ (hK y).ne']
  exact ⟨key hp hq, key hq hp⟩

/-!

## C. The delta function on the boundary

-/

/-- The normalised bulk-to-boundary propagator at radial coordinate `z`, times `z` to the power of
the scaling dimension minus the boundary dimension, is the inverse of `z` to the power of the
boundary dimension times the propagator from the origin at unit radial coordinate, with the
separation on the boundary measured in units of `z`. -/
lemma rpow_mul_normalizedScalarBulkToBoundaryPropagator (hz : 0 < z) :
    z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) =
      z⁻¹ ^ d * normalizedScalarBulkToBoundaryPropagator Δ 0 (1, z⁻¹ • (x - y)) := by
  have h : z ^ Δ ≠ 0 := (rpow_pos_of_pos hz Δ).ne'
  rw [normalizedScalarBulkToBoundaryPropagator_eq, normalizedScalarBulkToBoundaryPropagator_eq,
    scalarBulkToBoundaryPropagator_eq_rpow_neg_mul hz, rpow_sub hz, rpow_neg hz.le, rpow_natCast,
    inv_pow]
  field_simp

/-- The normalised bulk-to-boundary propagator at unit radial coordinate falls off along the
boundary faster than the inverse of the distance from its boundary point to the power of the
boundary dimension, when the scaling dimension exceeds half the dimension of the boundary. -/
lemma tendsto_norm_pow_mul_normalizedScalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) :
    Tendsto (fun u : Space d => ‖u‖ ^ d * normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u))
      (Bornology.cobounded (Space d)) (𝓝 0) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  have hc : 0 ≤ Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) :=
    div_nonneg (Gamma_pos_of_pos hΔ₀).le
      (mul_nonneg (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le)
  have hr : Tendsto (fun r : ℝ => Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) *
      r ^ (-(2 * Δ - d))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (show 0 < 2 * Δ - d by linarith)).const_mul
      (Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)))
  refine squeeze_zero' (Eventually.of_forall fun u => mul_nonneg (by positivity)
    (normalizedScalarBulkToBoundaryPropagator_pos hΔ one_pos).le) ?_
    (hr.comp tendsto_norm_cobounded_atTop)
  filter_upwards [(tendsto_norm_cobounded_atTop (E := Space d)).eventually_gt_atTop 0] with u hu
  have hle : (1 / (1 ^ 2 + ‖u - 0‖ ^ 2)) ^ Δ ≤ (‖u‖ ^ 2)⁻¹ ^ Δ := by
    rw [sub_zero, one_div]
    exact rpow_le_rpow (by positivity) (inv_anti₀ (by positivity) (by linarith [sq_nonneg ‖u‖]))
      hΔ₀.le
  rw [normalizedScalarBulkToBoundaryPropagator_eq, scalarBulkToBoundaryPropagator_eq,
    Function.comp_apply, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hle (by positivity)).trans_eq ?_) hc
  rw [inv_rpow (by positivity), ← rpow_natCast ‖u‖ 2, ← rpow_mul hu.le, ← rpow_neg hu.le,
    ← rpow_natCast ‖u‖ d, ← rpow_add hu]
  congr 1
  push_cast
  ring

/-- Near the boundary the normalised bulk-to-boundary propagator, times the radial coordinate to
the power of the scaling dimension minus the boundary dimension, acts as a delta function at its
boundary point on integrable functions that are continuous there, when the scaling dimension
exceeds half the dimension of the boundary. -/
lemma tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul (hΔ : d / 2 < Δ)
    {f : Space d → ℝ} (hf : Integrable f) (hy : ContinuousAt f y) :
    Tendsto (fun z => ∫ x, z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f x)
      (𝓝[>] 0) (𝓝 (f y)) := by
  have h := tendsto_integral_comp_smul_smul_of_integrable' (μ := (volume : Measure (Space d)))
    (φ := fun u => normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u))
    (fun u => (normalizedScalarBulkToBoundaryPropagator_pos hΔ one_pos).le)
    (by rw [integral_normalizedScalarBulkToBoundaryPropagator hΔ 0 one_pos, one_rpow])
    (by simpa only [Space.finrank_eq_dim] using
      tendsto_norm_pow_mul_normalizedScalarBulkToBoundaryPropagator hΔ) hf hy
  refine (h.comp tendsto_inv_nhdsGT_zero).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [Space.finrank_eq_dim, smul_eq_mul]
  rw [normalizedScalarBulkToBoundaryPropagator_comm Δ y z x,
    rpow_mul_normalizedScalarBulkToBoundaryPropagator hz]

/-- Near the boundary the normalised bulk-to-boundary propagator, times the radial coordinate to
the power of the scaling dimension minus the boundary dimension, acts as a delta function at its
boundary point on bounded continuous functions, when the scaling dimension exceeds half the
dimension of the boundary. -/
lemma tendsto_integral_rpow_mul_normalizedScalarBulkToBoundaryPropagator_mul_of_bounded
    (hΔ : d / 2 < Δ) {f : Space d → ℝ} {C : ℝ} (hf : Continuous f) (hC : ∀ x, |f x| ≤ C)
    (y : Space d) :
    Tendsto (fun z => ∫ x, z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f x)
      (𝓝[>] 0) (𝓝 (f y)) := by
  have hK (u : Space d) : 0 < normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) :=
    normalizedScalarBulkToBoundaryPropagator_pos hΔ one_pos
  have hlim : Tendsto (fun z : ℝ => ∫ u : Space d,
      normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) * f (y + z • u)) (𝓝[>] 0)
      (𝓝 (∫ u : Space d, normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) * f y)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun u => normalizedScalarBulkToBoundaryPropagator Δ 0 (1, u) * C)
      (Eventually.of_forall fun z => Measurable.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun z => ae_of_all _ fun u => ?_)
      ((integrable_normalizedScalarBulkToBoundaryPropagator hΔ 0 one_pos).mul_const C)
      (ae_of_all _ fun u => ?_)
    · rw [norm_mul, norm_of_nonneg (hK u).le]
      exact mul_le_mul_of_nonneg_left (hC _) (hK u).le
    · refine (((hf.tendsto' (y + (0 : ℝ) • u) (f y) (by rw [zero_smul, add_zero])).comp
        (Continuous.tendsto (by fun_prop) 0)).mono_left nhdsWithin_le_nhds).const_mul _
  rw [integral_mul_const, integral_normalizedScalarBulkToBoundaryPropagator hΔ 0 one_pos,
    one_rpow, one_mul] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  have hz0 : (0 : ℝ) < z := hz
  have hs := Measure.integral_comp_smul (volume : Measure (Space d)) (fun x =>
    z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, y + x) * f (y + x)) z
  rw [Space.finrank_eq_dim, abs_of_pos (inv_pos.mpr (pow_pos hz0 d)), smul_eq_mul] at hs
  rw [← integral_add_left_eq_self y (μ := (volume : Measure (Space d)))
    (f := fun x => z ^ (Δ - d) * normalizedScalarBulkToBoundaryPropagator Δ y (z, x) * f x),
    ← mul_right_inj' (inv_ne_zero (pow_pos hz0 d).ne'), ← hs, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only
  rw [rpow_mul_normalizedScalarBulkToBoundaryPropagator hz0, add_sub_cancel_left,
    inv_smul_smul₀ hz0.ne', inv_pow, mul_assoc]

/-!

## D. The Klein–Gordon equation

-/

variable (A : EuclideanAdS d)

/-- The normalised bulk-to-boundary propagator solves the Klein–Gordon equation in anti-de Sitter
space when the squared mass times the squared anti-de Sitter radius equals `Δ (Δ − d)`, where `Δ`
is the scaling dimension and `d` is the dimension of the boundary. -/
lemma laplaceBeltrami_normalizedScalarBulkToBoundaryPropagator_sub_mul_eq_zero {massSq : ℝ}
    {p : ℝ × Space d} (hm : massSq * A.radius ^ 2 = Δ * (Δ - d)) (hz : 0 < p.1) :
    A.laplaceBeltrami (normalizedScalarBulkToBoundaryPropagator Δ y) p -
      massSq * normalizedScalarBulkToBoundaryPropagator Δ y p = 0 := by
  have h : normalizedScalarBulkToBoundaryPropagator Δ y = fun q =>
      Gamma Δ / (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2)) * scalarBulkToBoundaryPropagator Δ y q :=
    funext (normalizedScalarBulkToBoundaryPropagator_eq Δ y)
  rw [h, A.laplaceBeltrami_const_mul, mul_left_comm, ← mul_sub,
    A.laplaceBeltrami_scalarBulkToBoundaryPropagator_sub_mul_eq_zero hm hz, mul_zero]

end EuclideanAdS
