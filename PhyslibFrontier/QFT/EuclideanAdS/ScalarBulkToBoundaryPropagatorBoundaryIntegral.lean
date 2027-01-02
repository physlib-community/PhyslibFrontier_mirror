/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundarySchwingerKernel
/-!

# The integral of the scalar bulk-to-boundary propagator over the boundary

## i. Overview

In Euclidean anti-de Sitter space of dimension `d + 1`, the scalar bulk-to-boundary propagator
builds a scalar field in the bulk from its value on the boundary. For scaling dimension `Δ` it is
`(z / (z² + ‖x − y‖²))^Δ` up to a constant. Here `z` is the radial coordinate of the bulk point,
`x` is its boundary position and `y` is the boundary point. The integral of the propagator over
`x` fixes that constant. Near the boundary, `z ^ (Δ − d)` times the propagator tends to a delta
function at `y`, and the integral is the total weight of that delta function.

The integral at fixed `z > 0` converges when `Δ > d/2`. It is then
`π ^ (d/2) Γ(Δ − d/2) / Γ(Δ)` times `z ^ (d − Δ)`.

## ii. Key results

- `EuclideanAdS.integral_scalarBulkToBoundaryPropagator` : the integral of the propagator over
  the boundary.
- `EuclideanAdS.integrable_scalarBulkToBoundaryPropagator` : the integral converges.

## iii. Table of contents

- A. The integral over the boundary

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (11), the propagator with the normalisation
  constant that this integral fixes, and equation (12), its behaviour near the boundary.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace EuclideanAdS

variable {d : ℕ} {Δ z : ℝ}

/-!

## A. The integral over the boundary

-/

lemma lintegral_ofReal_Gamma_mul_scalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d)
    (hz : 0 < z) :
    ∫⁻ x, ENNReal.ofReal (Gamma Δ * scalarBulkToBoundaryPropagator Δ y (z, x)) =
      ENNReal.ofReal (π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2) * z ^ (d - Δ)) := by
  have hΔ₀ : 0 < Δ := lt_of_le_of_lt (by positivity) hΔ
  have hI : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hK {x : Space d} {s : ℝ} (hs : s ∈ Ioi (0 : ℝ)) :
      0 ≤ scalarBulkToBoundarySchwingerKernel Δ y s (z, x) :=
    scalarBulkToBoundarySchwingerKernel_nonneg Δ y (le_of_lt hs) hz.le
  have hswap := lintegral_lintegral_swap (μ := (volume : Measure (Space d)))
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x s => ENNReal.ofReal (scalarBulkToBoundarySchwingerKernel Δ y s (z, x)))
    (by
      refine Measurable.aemeasurable ?_
      simp only [Function.uncurry_def]
      fun_prop)
  have hint : ∫ s in Ioi 0, π ^ (d / 2 : ℝ) * z ^ Δ * (s ^ (Δ - d / 2 - 1) * exp (-(z ^ 2 * s))) =
      π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2) * z ^ (d - Δ) := by
    rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (sub_pos.mpr hΔ) (pow_pos hz 2),
      one_div, ← rpow_natCast, ← rpow_neg hz.le, ← rpow_mul hz.le,
      show (d : ℝ) - Δ = Δ + -(2 : ℕ) * (Δ - d / 2) by push_cast; ring, rpow_add hz]
    ring
  have hpos : 0 < π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2) * z ^ (d - Δ) :=
    mul_pos (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ))) (rpow_pos_of_pos hz _)
  have hx (x : Space d) : ENNReal.ofReal (Gamma Δ * scalarBulkToBoundaryPropagator Δ y (z, x)) =
      ∫⁻ s in Ioi 0, ENNReal.ofReal (scalarBulkToBoundarySchwingerKernel Δ y s (z, x)) := by
    have h := integral_scalarBulkToBoundarySchwingerKernel hΔ₀ y (p := (z, x)) hz
    rw [← h]
    exact ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (h.trans_ne
      (mul_pos (Gamma_pos_of_pos hΔ₀) (scalarBulkToBoundaryPropagator_pos hz)).ne'))
      ((ae_restrict_mem hI).mono fun s hs => hK hs)
  have hs : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ x, ENNReal.ofReal (scalarBulkToBoundarySchwingerKernel Δ y s (z, x)) = ENNReal.ofReal
        (π ^ (d / 2 : ℝ) * z ^ Δ * (s ^ (Δ - d / 2 - 1) * exp (-(z ^ 2 * s)))) := by
    intro s hs
    have hs0 : 0 < s := hs
    have h := integral_scalarBulkToBoundarySchwingerKernel_mk Δ y hs0 z
    rw [← h]
    exact (ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero
      (h.trans_ne (by positivity))) (ae_of_all _ fun x => hK hs)).symm
  rw [lintegral_congr hx, hswap, setLIntegral_congr_fun hI hs, ← hint]
  exact (ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero (hint.trans_ne hpos.ne'))
    ((ae_restrict_mem hI).mono fun s (hs : 0 < s) => by positivity)).symm

/-- The integral of the bulk-to-boundary propagator over the boundary position of the bulk point
is a ratio of Gamma functions times the radial coordinate to the power of the boundary dimension
minus the scaling dimension, when the scaling dimension exceeds half the dimension of the
boundary. -/
lemma integral_scalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d) (hz : 0 < z) :
    ∫ x, scalarBulkToBoundaryPropagator Δ y (z, x) =
      π ^ (d / 2 : ℝ) * Gamma (Δ - d / 2) / Gamma Δ * z ^ (d - Δ) := by
  have hΓ := Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hΔ)
  refine mul_left_cancel₀ hΓ.ne' ?_
  rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun x => (mul_pos hΓ (scalarBulkToBoundaryPropagator_pos hz)).le)
    (Measurable.aestronglyMeasurable (by fun_prop)),
    lintegral_ofReal_Gamma_mul_scalarBulkToBoundaryPropagator hΔ y hz,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by positivity)
      (Gamma_pos_of_pos (sub_pos.mpr hΔ)).le) (rpow_nonneg hz.le _))]
  field_simp

/-- The bulk-to-boundary propagator at fixed positive radial coordinate is integrable over the
boundary position of the bulk point, when the scaling dimension exceeds half the dimension of the
boundary. -/
lemma integrable_scalarBulkToBoundaryPropagator (hΔ : d / 2 < Δ) (y : Space d) (hz : 0 < z) :
    Integrable fun x => scalarBulkToBoundaryPropagator Δ y (z, x) :=
  .of_integral_ne_zero ((integral_scalarBulkToBoundaryPropagator hΔ y hz).trans_ne
    (mul_pos (div_pos (mul_pos (by positivity) (Gamma_pos_of_pos (sub_pos.mpr hΔ)))
      (Gamma_pos_of_pos (lt_of_le_of_lt (by positivity) hΔ))) (rpow_pos_of_pos hz _)).ne')

end EuclideanAdS
