/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Physlib.SpaceAndTime.Space.Integrals.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.Basic
/-!

# The massless scalar box integral in four Euclidean dimensions

## i. Overview

The massless scalar box integral with four external points is the integral over
four-dimensional Euclidean space of the product of the inverse squared distances to
those points. In momentum space the points are the dual coordinates of the external
momenta. The normalisation is `d⁴X` with no factors of `π`.

For four distinct external points the integral converges. The pole of the integrand at each
external point is that of a single massless propagator, which is integrable in four
dimensions. Far from the external points the integrand falls off as the inverse eighth power
of the distance.

## ii. Key results

- `FeynmanParametrisation.masslessBoxIntegral` is the box integral.
- `FeynmanParametrisation.masslessBoxIntegral_eq_toReal_lintegral` writes it through the
  lower Lebesgue integral of its nonnegative integrand.
- `FeynmanParametrisation.integrable_masslessBoxIntegrand` is the convergence of the box
  integral with distinct external points.
- `FeynmanParametrisation.masslessBoxIntegral_pos` says that it is then positive.

## iii. Table of contents

- A. The box integral
- B. Convergence for distinct external points

## iv. References

* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 4.1.1, the
  `Δ = 1` case of equation (4.1). <https://ar5iv.labs.arxiv.org/html/2201.09626#S4.SS1>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace FeynmanParametrisation

/-!

## A. The box integral

-/

/-- The integrand of the massless scalar box integral in four Euclidean dimensions, the product of
the four massless propagators joining the integration point `X` to the box's external points
`p i`. At an external point Lean returns zero. -/
def masslessBoxIntegrand (p : Fin 4 → Space 4) (X : Space 4) : ℝ :=
  ∏ i, scalarPropagator (‖X - p i‖ ^ 2)

/-- The massless scalar box integral with four external points in four Euclidean dimensions.
If the integral diverges Lean returns zero, not a physical value. -/
def masslessBoxIntegral (p : Fin 4 → Space 4) : ℝ :=
  ∫ X, masslessBoxIntegrand p X

variable {p : Fin 4 → Space 4}

lemma masslessBoxIntegrand_eq_prod_inv (p : Fin 4 → Space 4) (X : Space 4) :
    masslessBoxIntegrand p X = ∏ i, (‖X - p i‖ ^ 2)⁻¹ := by
  simp only [masslessBoxIntegrand, scalarPropagator_eq_inv]

lemma masslessBoxIntegrand_nonneg (p : Fin 4 → Space 4) (X : Space 4) :
    0 ≤ masslessBoxIntegrand p X := by
  rw [masslessBoxIntegrand_eq_prod_inv]
  positivity

@[fun_prop]
lemma measurable_masslessBoxIntegrand (p : Fin 4 → Space 4) :
    Measurable (masslessBoxIntegrand p) := by
  rw [funext (masslessBoxIntegrand_eq_prod_inv p)]
  fun_prop

/-- The massless box integrand is unchanged by a linear isometry of four-dimensional Euclidean
space that fixes all four external points. -/
lemma masslessBoxIntegrand_linearIsometryEquiv_apply (e : Space 4 ≃ₗᵢ[ℝ] Space 4)
    (he : ∀ i, e (p i) = p i) (X : Space 4) :
    masslessBoxIntegrand p (e X) = masslessBoxIntegrand p X := by
  simp only [masslessBoxIntegrand_eq_prod_inv]
  refine Finset.prod_congr rfl fun i _ => ?_
  conv_lhs => rw [← he i]
  rw [← map_sub, LinearIsometryEquiv.norm_map]

lemma masslessBoxIntegral_eq_toReal_lintegral (p : Fin 4 → Space 4) :
    masslessBoxIntegral p = (∫⁻ X, ENNReal.ofReal (masslessBoxIntegrand p X)).toReal :=
  integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (masslessBoxIntegrand_nonneg p))
    (measurable_masslessBoxIntegrand p).aestronglyMeasurable

/-!

## B. Convergence for distinct external points

-/

variable {X : Space 4} {δ : ℝ}

/-- Away from its four external points the massless box integrand is positive. -/
lemma masslessBoxIntegrand_pos (hX : ∀ i, X ≠ p i) : 0 < masslessBoxIntegrand p X := by
  rw [masslessBoxIntegrand_eq_prod_inv]
  exact Finset.prod_pos fun i _ => inv_pos.mpr
    (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hX i))) 2)

/-- Within a distance `δ` of an external point which is at least `2 * δ` away from the other
three, the massless box integrand is at most the propagator joining the integration point to
that external point, divided by `δ ^ 6`. -/
lemma masslessBoxIntegrand_le_of_mem_ball (hδ : 0 < δ) {j : Fin 4}
    (hp : ∀ i, i ≠ j → 2 * δ ≤ ‖p i - p j‖) (hX : X ∈ Metric.ball (p j) δ) :
    masslessBoxIntegrand p X ≤ (δ ^ 6)⁻¹ * scalarPropagator (‖X - p j‖ ^ 2) := by
  have hj : ‖X - p j‖ < δ := by rwa [mem_ball_iff_norm] at hX
  have hi : ∀ i ∈ Finset.univ.erase j, scalarPropagator (‖X - p i‖ ^ 2) ≤ (δ ^ 2)⁻¹ := by
    intro i hi
    have hij := hp i (Finset.ne_of_mem_erase hi)
    have h := norm_sub_le (X - p j) (X - p i)
    rw [sub_sub_sub_cancel_left] at h
    rw [scalarPropagator_eq_inv]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hδ.le (by linarith) 2)
  rw [masslessBoxIntegrand, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (scalarPropagator_nonneg (by positivity))
  refine (Finset.prod_le_prod₀ (fun i _ => scalarPropagator_nonneg (by positivity))
    hi).trans_eq ?_
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
    Fintype.card_fin, ← inv_pow, ← pow_mul, inv_pow]

/-- At a distance of at least `δ` from all four external points, the massless box integrand is
at most a constant times the inverse eighth power of one plus the distance of the integration
point `X` from the origin. -/
lemma masslessBoxIntegrand_le_of_forall_le_norm_sub (hδ : 0 < δ) (hX : ∀ i, δ ≤ ‖X - p i‖) :
    masslessBoxIntegrand p X ≤ (1 + (1 + ∑ i, ‖p i‖) / δ) ^ 8 * (1 + ‖X‖) ^ (-8 : ℝ) := by
  have hi : ∀ i, scalarPropagator (‖X - p i‖ ^ 2) ≤
      (1 + (1 + ∑ i, ‖p i‖) / δ) ^ 2 * ((1 + ‖X‖) ^ 2)⁻¹ := by
    intro i
    have hpos : 0 < ‖X - p i‖ := hδ.trans_le (hX i)
    have h1 : ‖X‖ ≤ ‖X - p i‖ + ‖p i‖ := by simpa using norm_add_le (X - p i) (p i)
    have h2 : ‖p i‖ ≤ ∑ i, ‖p i‖ :=
      Finset.single_le_sum (fun i _ => norm_nonneg (p i)) (Finset.mem_univ i)
    have h3 : 1 + ∑ i, ‖p i‖ ≤ (1 + ∑ i, ‖p i‖) / δ * ‖X - p i‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      exact mul_le_mul_of_nonneg_left (hX i) (by positivity)
    have hle : 1 + ‖X‖ ≤ (1 + (1 + ∑ i, ‖p i‖) / δ) * ‖X - p i‖ := by linarith
    rw [scalarPropagator_eq_inv, ← div_eq_mul_inv, le_div_iff₀ (by positivity),
      inv_mul_le_iff₀ (by positivity), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by positivity) hle 2
  refine (Finset.prod_le_prod₀ (fun i _ => scalarPropagator_nonneg (by positivity))
    fun i _ => hi i).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_neg (by positivity),
    show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow, ← pow_mul, inv_pow,
    ← pow_mul]

/-- The massless scalar box integral with four distinct external points converges. -/
lemma integrable_masslessBoxIntegrand (hp : Function.Injective p) :
    Integrable (masslessBoxIntegrand p) := by
  obtain ⟨⟨k, l⟩, hkl, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin 4)).offDiag
    (fun ij => ‖p ij.1 - p ij.2‖) ⟨(0, 1), by decide⟩
  have hδ : 0 < ‖p k - p l‖ / 2 :=
    half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr (hp.ne (Finset.mem_offDiag.mp hkl).2.2)))
  have hsep (i j : Fin 4) (hij : i ≠ j) : 2 * (‖p k - p l‖ / 2) ≤ ‖p i - p j‖ := by
    rw [mul_div_cancel₀ _ two_ne_zero]
    exact hmin (i, j) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ i, Finset.mem_univ j, hij⟩)
  have hm := (measurable_masslessBoxIntegrand p).aestronglyMeasurable (μ := volume)
  have hnear : IntegrableOn (masslessBoxIntegrand p)
      (⋃ j, Metric.ball (p j) (‖p k - p l‖ / 2)) := by
    refine integrableOn_finite_iUnion.mpr fun j => Integrable.mono'
      ((integrableOn_scalarPropagator_norm_sub_sq_ball
        (by rw [Space.finrank_eq_dim]; norm_num) (p j) _).const_mul ((‖p k - p l‖ / 2) ^ 6)⁻¹)
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with X hX
    rw [Real.norm_of_nonneg (masslessBoxIntegrand_nonneg p X)]
    exact masslessBoxIntegrand_le_of_mem_ball hδ (fun i hi => hsep i j hi) hX
  have hfar : IntegrableOn (masslessBoxIntegrand p)
      (⋃ j, Metric.ball (p j) (‖p k - p l‖ / 2))ᶜ := by
    refine Integrable.mono' ((integrable_one_add_norm (r := 8)
      (by rw [Space.finrank_eq_dim]; norm_num)).const_mul
        ((1 + (1 + ∑ i, ‖p i‖) / (‖p k - p l‖ / 2)) ^ 8)).integrableOn hm.restrict ?_
    filter_upwards [ae_restrict_mem
      (MeasurableSet.iUnion fun j => measurableSet_ball).compl] with X hX
    rw [Real.norm_of_nonneg (masslessBoxIntegrand_nonneg p X)]
    refine masslessBoxIntegrand_le_of_forall_le_norm_sub hδ fun i => ?_
    rw [← not_lt, ← mem_ball_iff_norm]
    exact fun h => hX (Set.mem_iUnion.mpr ⟨i, h⟩)
  rw [← integrableOn_univ, ← Set.union_compl_self (⋃ j, Metric.ball (p j) (‖p k - p l‖ / 2))]
  exact hnear.union hfar

/-- The massless scalar box integral with four distinct external points is positive. -/
lemma masslessBoxIntegral_pos (hp : Function.Injective p) : 0 < masslessBoxIntegral p := by
  rw [masslessBoxIntegral, integral_pos_iff_support_of_nonneg (masslessBoxIntegrand_nonneg p)
    (integrable_masslessBoxIntegrand hp)]
  have hs : (Set.range p)ᶜ ⊆ Function.support (masslessBoxIntegrand p) := fun X hX =>
    (masslessBoxIntegrand_pos fun i h => hX ⟨i, h.symm⟩).ne'
  refine lt_of_lt_of_le ?_ (measure_mono hs)
  rw [Set.compl_eq_univ_sdiff, measure_sdiff_null ((Set.finite_range p).measure_zero volume)]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

end FeynmanParametrisation
