/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.ScalarBulkToBoundarySchwingerKernel
public import PhyslibFrontier.QFT.EuclideanAdS.ThreePointWittenDiagramAtInfinity
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.Gamma.Beta
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Function.JacobianOneDim
/-!

# The Schwinger integrand of the three-point Witten diagram

## i. Overview

The coefficient of the holographic three-point function of three scalar operators is the
three-point Witten diagram with its third operator at infinity and the other two at unit
separation. Its two bulk-to-boundary propagators, of scaling dimensions `Δ 0` and `Δ 1`, are
written with Schwinger parameters `s` and `t`. The integral over the bulk point is then a Gaussian
integral over its boundary position and a Gamma integral over its radial coordinate.

What is left is an integral over the two Schwinger parameters of the three-point Schwinger
integrand `s ^ (Δ 0 − 1) t ^ (Δ 1 − 1) (s + t) ^ (−(Δ 0 + Δ 1 + Δ 2)/2) exp (−s t/(s + t))`,
where `Δ 2` is the scaling dimension of the operator at infinity. The integrands are not negative,
so the order of the integrations can be exchanged whether or not the diagram converges.

The integral of the Schwinger integrand converges exactly when each scaling dimension is less than
the sum of the other two. Writing `t` as `s` times the ratio `r` of the two parameters turns the
integral over `s` into a Gamma integral. The integral over `r` is then a Beta integral, so the
result is a ratio of Gamma functions. When one scaling dimension is at least the sum of the other
two, the Gamma integral or the Beta integral diverges.

## ii. Key results

- `EuclideanAdS.threePointSchwingerIntegrand` : the integrand over the two Schwinger parameters.
- `EuclideanAdS.integral_threePointSchwingerIntegrand` : its integral over the two Schwinger
  parameters, in Gamma functions.
- `EuclideanAdS.integrableOn_threePointSchwingerIntegrand_iff` : the scaling dimensions for which
  that integral converges.
- `EuclideanAdS.integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure` : the integral
  over the bulk point at fixed Schwinger parameters.
- `EuclideanAdS.threePointWittenDiagramAtInfinity_eq_integral_threePointSchwingerIntegrand` : the
  diagram as an integral over the Schwinger parameters.

## iii. Table of contents

- A. The Schwinger integrand
- B. The integral over the Schwinger parameters
- C. The integral over the bulk point
- D. The diagram as an integral over the Schwinger parameters

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equation (21), the diagram with one operator at
  infinity, and equations (22) and (23), its integral over the bulk point and the Gamma functions
  it gives. The reference evaluates that integral with Feynman parameters; Schwinger parameters
  are used here.
  <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d) {Δ : Fin 3 → ℝ} {s t : ℝ} {u : Space d}

/-!

## A. The Schwinger integrand

-/

/-- The integrand of the three-point Witten diagram with its third operator at infinity and the
other two at unit separation, as a function of two Schwinger parameters `s` and `t`. These are the
Schwinger parameters of the diagram's two bulk-to-boundary propagators. The bulk point is already
integrated over, and a constant factor is left out. The scaling dimensions of the two propagators
are `Δ 0` and `Δ 1`, and `Δ 2` is that of the operator at infinity. -/
def threePointSchwingerIntegrand (Δ : Fin 3 → ℝ) (s t : ℝ) : ℝ :=
  s ^ (Δ 0 - 1) * t ^ (Δ 1 - 1) * (s + t) ^ (-(Δ 0 + Δ 1 + Δ 2) / 2) * exp (-(s * t / (s + t)))

lemma threePointSchwingerIntegrand_eq (Δ : Fin 3 → ℝ) (s t : ℝ) :
    threePointSchwingerIntegrand Δ s t = s ^ (Δ 0 - 1) * t ^ (Δ 1 - 1) *
      (s + t) ^ (-(Δ 0 + Δ 1 + Δ 2) / 2) * exp (-(s * t / (s + t))) := rfl

lemma threePointSchwingerIntegrand_pos (Δ : Fin 3 → ℝ) (hs : 0 < s) (ht : 0 < t) :
    0 < threePointSchwingerIntegrand Δ s t := by
  rw [threePointSchwingerIntegrand_eq]
  positivity

@[fun_prop]
lemma measurable_threePointSchwingerIntegrand (Δ : Fin 3 → ℝ) :
    Measurable fun q : ℝ × ℝ => threePointSchwingerIntegrand Δ q.1 q.2 := by
  simp only [threePointSchwingerIntegrand_eq]
  fun_prop

/-!

## B. The integral over the Schwinger parameters

-/

lemma mul_threePointSchwingerIntegrand_mul (Δ : Fin 3 → ℝ) {r : ℝ} (hs : 0 < s) (hr : 0 < r) :
    s * threePointSchwingerIntegrand Δ s (s * r) =
      r ^ (Δ 1 - 1) * (1 + r) ^ (-(Δ 0 + Δ 1 + Δ 2) / 2) *
        (s ^ ((Δ 0 + Δ 1 - Δ 2) / 2 - 1) * exp (-(r / (1 + r) * s))) := by
  have h1r : 0 < 1 + r := by positivity
  have hexp : s * (s * r) / (s * (1 + r)) = r / (1 + r) * s := by
    field_simp
  have hpow : s ^ (1 : ℝ) * s ^ (Δ 0 - 1) * s ^ (Δ 1 - 1) * s ^ (-(Δ 0 + Δ 1 + Δ 2) / 2) =
      s ^ ((Δ 0 + Δ 1 - Δ 2) / 2 - 1) := by
    rw [← rpow_add hs, ← rpow_add hs, ← rpow_add hs]
    congr 1
    ring
  rw [rpow_one] at hpow
  rw [threePointSchwingerIntegrand_eq, show s + s * r = s * (1 + r) by ring, hexp,
    mul_rpow hs.le hr.le, mul_rpow hs.le h1r.le, ← hpow]
  ring

/-- As a lower Lebesgue integral, the integral of the three-point Schwinger integrand over the two
Schwinger parameters is its integral over the first parameter and the ratio of the two
parameters. -/
lemma lintegral_threePointSchwingerIntegrand_eq_lintegral_lintegral (Δ : Fin 3 → ℝ) :
    ∫⁻ q in Ioi 0 ×ˢ Ioi 0, ENNReal.ofReal (threePointSchwingerIntegrand Δ q.1 q.2) =
      ∫⁻ r in Ioi 0, ∫⁻ s in Ioi 0,
        ENNReal.ofReal (s * threePointSchwingerIntegrand Δ s (s * r)) := by
  have hI : MeasurableSet (Ioi (0 : ℝ)) := measurableSet_Ioi
  have hsub : ∀ s ∈ Ioi (0 : ℝ),
      ∫⁻ t in Ioi 0, ENNReal.ofReal (threePointSchwingerIntegrand Δ s t) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (s * threePointSchwingerIntegrand Δ s (s * r)) := by
    intro s hs
    have hs0 : 0 < s := hs
    have h := lintegral_image_eq_lintegral_abs_deriv_mul hI
      (fun r _ => (hasDerivAt_const_mul s).hasDerivWithinAt) (mul_right_injective₀ hs0.ne').injOn
      (fun t => ENNReal.ofReal (threePointSchwingerIntegrand Δ s t))
    rw [image_const_mul_Ioi_zero hs0] at h
    rw [h]
    exact setLIntegral_congr_fun hI fun r _ => by
      rw [abs_of_pos hs0, ← ENNReal.ofReal_mul hs0.le]
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioi (0 : ℝ)))
    (f := fun s r => ENNReal.ofReal (s * threePointSchwingerIntegrand Δ s (s * r)))
    (by
      refine Measurable.aemeasurable ?_
      simp only [Function.uncurry_def]
      fun_prop)
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod _ (Measurable.aemeasurable (by fun_prop)), setLIntegral_congr_fun hI hsub, hswap]

/-- At a fixed ratio of the two Schwinger parameters, the integral of the three-point Schwinger
integrand over the first parameter is a Gamma function times the integrand of a Beta integral over
the ratio, when the scaling dimension of the operator at infinity is less than the sum of the
other two. -/
lemma lintegral_mul_threePointSchwingerIntegrand_mul {r : ℝ} (hr : 0 < r)
    (h₂ : Δ 2 < Δ 0 + Δ 1) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (s * threePointSchwingerIntegrand Δ s (s * r)) =
      ENNReal.ofReal (Gamma ((Δ 0 + Δ 1 - Δ 2) / 2)) * ENNReal.ofReal
        (r ^ ((Δ 1 + Δ 2 - Δ 0) / 2 - 1) *
          (1 + r) ^ (-((Δ 1 + Δ 2 - Δ 0) / 2 + (Δ 2 + Δ 0 - Δ 1) / 2))) := by
  have hg₂ : 0 < (Δ 0 + Δ 1 - Δ 2) / 2 := by linarith
  have h1r : 0 < 1 + r := by positivity
  have hint : ∫ s in Ioi 0, s * threePointSchwingerIntegrand Δ s (s * r) =
      Gamma ((Δ 0 + Δ 1 - Δ 2) / 2) * (r ^ ((Δ 1 + Δ 2 - Δ 0) / 2 - 1) *
        (1 + r) ^ (-((Δ 1 + Δ 2 - Δ 0) / 2 + (Δ 2 + Δ 0 - Δ 1) / 2))) := by
    rw [setIntegral_congr_fun measurableSet_Ioi fun s hs =>
        mul_threePointSchwingerIntegrand_mul Δ hs hr,
      integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi hg₂ (div_pos hr h1r), one_div_div,
      div_rpow h1r.le hr.le,
      show Δ 1 - 1 = (Δ 1 + Δ 2 - Δ 0) / 2 - 1 + (Δ 0 + Δ 1 - Δ 2) / 2 by ring,
      show -(Δ 0 + Δ 1 + Δ 2) / 2 = -((Δ 1 + Δ 2 - Δ 0) / 2 + (Δ 2 + Δ 0 - Δ 1) / 2) +
        -((Δ 0 + Δ 1 - Δ 2) / 2) by ring,
      rpow_add hr, rpow_add h1r, rpow_neg h1r.le ((Δ 0 + Δ 1 - Δ 2) / 2)]
    field_simp
  rw [← ENNReal.ofReal_mul (Gamma_pos_of_pos hg₂).le, ← hint]
  exact (ofReal_integral_eq_lintegral_ofReal
    (.of_integral_ne_zero (hint.trans_ne (mul_pos (Gamma_pos_of_pos hg₂) (by positivity)).ne'))
    ((ae_restrict_mem measurableSet_Ioi).mono fun s (hs : 0 < s) =>
      mul_nonneg hs.le (threePointSchwingerIntegrand_pos Δ hs (mul_pos hs hr)).le)).symm

/-- At a fixed ratio of the two Schwinger parameters, the integral of the three-point Schwinger
integrand over the first parameter is infinite, when the scaling dimension of the operator at
infinity is at least the sum of the other two. -/
lemma lintegral_mul_threePointSchwingerIntegrand_mul_eq_top {r : ℝ} (hr : 0 < r)
    (h₂ : Δ 0 + Δ 1 ≤ Δ 2) :
    ∫⁻ s in Ioi 0, ENNReal.ofReal (s * threePointSchwingerIntegrand Δ s (s * r)) = ⊤ := by
  have h1r : 0 < 1 + r := by positivity
  rw [setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) => by
      rw [mul_threePointSchwingerIntegrand_mul Δ hs hr, ENNReal.ofReal_mul (by positivity)],
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_mul_exp_neg_mul_Ioi_eq_top (by linarith),
    ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']

/-- As a lower Lebesgue integral, the integral of the three-point Schwinger integrand over the two
Schwinger parameters is a ratio of Gamma functions of the scaling dimensions, when each scaling
dimension is less than the sum of the other two. -/
lemma lintegral_threePointSchwingerIntegrand (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) :
    ∫⁻ q in Ioi 0 ×ˢ Ioi 0, ENNReal.ofReal (threePointSchwingerIntegrand Δ q.1 q.2) =
      ENNReal.ofReal (Gamma ((Δ 0 + Δ 1 - Δ 2) / 2) * Gamma ((Δ 1 + Δ 2 - Δ 0) / 2) *
        Gamma ((Δ 2 + Δ 0 - Δ 1) / 2) / Gamma (Δ 2)) := by
  rw [lintegral_threePointSchwingerIntegrand_eq_lintegral_lintegral,
    setLIntegral_congr_fun measurableSet_Ioi fun r hr =>
      lintegral_mul_threePointSchwingerIntegrand_mul hr h₂,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_rpow_mul_one_add_rpow_Ioi (by linarith) (by linarith),
    ← ENNReal.ofReal_mul (Gamma_pos_of_pos (by linarith)).le,
    show (Δ 1 + Δ 2 - Δ 0) / 2 + (Δ 2 + Δ 0 - Δ 1) / 2 = Δ 2 by ring]
  congr 1
  ring

/-- As a lower Lebesgue integral, the integral of the three-point Schwinger integrand over the two
Schwinger parameters is infinite, when one scaling dimension is at least the sum of the other
two. -/
lemma lintegral_threePointSchwingerIntegrand_eq_top
    (h : Δ 1 + Δ 2 ≤ Δ 0 ∨ Δ 2 + Δ 0 ≤ Δ 1 ∨ Δ 0 + Δ 1 ≤ Δ 2) :
    ∫⁻ q in Ioi 0 ×ˢ Ioi 0, ENNReal.ofReal (threePointSchwingerIntegrand Δ q.1 q.2) = ⊤ := by
  rw [lintegral_threePointSchwingerIntegrand_eq_lintegral_lintegral]
  rcases lt_or_ge (Δ 2) (Δ 0 + Δ 1) with h₂ | h₂
  · rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr =>
        lintegral_mul_threePointSchwingerIntegrand_mul hr h₂,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_rpow_mul_one_add_rpow_Ioi_eq_top (by
        rcases h with h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
        · exact absurd h₂ h.not_gt),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr (Gamma_pos_of_pos (by linarith))).ne']
  · rw [setLIntegral_congr_fun measurableSet_Ioi fun r hr =>
        lintegral_mul_threePointSchwingerIntegrand_mul_eq_top hr h₂,
      setLIntegral_const, volume_Ioi, ENNReal.top_mul_top]

/-- The three-point Schwinger integrand is integrable over the two Schwinger parameters, when each
scaling dimension is less than the sum of the other two. -/
lemma integrableOn_threePointSchwingerIntegrand (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) :
    IntegrableOn (fun q : ℝ × ℝ => threePointSchwingerIntegrand Δ q.1 q.2) (Ioi 0 ×ˢ Ioi 0) := by
  refine (lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq =>
      (threePointSchwingerIntegrand_pos Δ hq.1 hq.2).le)).mp ?_
  rw [lintegral_threePointSchwingerIntegrand h₀ h₁ h₂]
  exact ENNReal.ofReal_ne_top

/-- The three-point Schwinger integrand is integrable over the two Schwinger parameters exactly
when each scaling dimension is less than the sum of the other two. -/
lemma integrableOn_threePointSchwingerIntegrand_iff :
    IntegrableOn (fun q : ℝ × ℝ => threePointSchwingerIntegrand Δ q.1 q.2) (Ioi 0 ×ˢ Ioi 0) ↔
      Δ 0 < Δ 1 + Δ 2 ∧ Δ 1 < Δ 2 + Δ 0 ∧ Δ 2 < Δ 0 + Δ 1 := by
  refine ⟨fun h => ?_, fun h => integrableOn_threePointSchwingerIntegrand h.1 h.2.1 h.2.2⟩
  by_contra hΔ
  simp only [not_and_or, not_lt] at hΔ
  exact (lintegral_ofReal_ne_top_iff_integrable (Measurable.aestronglyMeasurable (by fun_prop))
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq =>
      (threePointSchwingerIntegrand_pos Δ hq.1 hq.2).le)).mpr h
    (lintegral_threePointSchwingerIntegrand_eq_top hΔ)

/-- The integral of the three-point Schwinger integrand over the two Schwinger parameters is a
ratio of Gamma functions of the scaling dimensions, when each scaling dimension is less than the
sum of the other two. -/
lemma integral_threePointSchwingerIntegrand (h₀ : Δ 0 < Δ 1 + Δ 2) (h₁ : Δ 1 < Δ 2 + Δ 0)
    (h₂ : Δ 2 < Δ 0 + Δ 1) :
    ∫ q in Ioi 0 ×ˢ Ioi 0, threePointSchwingerIntegrand Δ q.1 q.2 =
      Gamma ((Δ 0 + Δ 1 - Δ 2) / 2) * Gamma ((Δ 1 + Δ 2 - Δ 0) / 2) *
        Gamma ((Δ 2 + Δ 0 - Δ 1) / 2) / Gamma (Δ 2) := by
  rw [integral_eq_lintegral_of_nonneg_ae
    ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq =>
      (threePointSchwingerIntegrand_pos Δ hq.1 hq.2).le)
    (Measurable.aestronglyMeasurable (by fun_prop)),
    lintegral_threePointSchwingerIntegrand h₀ h₁ h₂]
  exact ENNReal.toReal_ofReal (div_nonneg (mul_nonneg (mul_nonneg
    (Gamma_pos_of_pos (by linarith)).le (Gamma_pos_of_pos (by linarith)).le)
    (Gamma_pos_of_pos (by linarith)).le) (Gamma_pos_of_pos (by linarith)).le)

/-!

## C. The integral over the bulk point

-/

/-- At fixed Schwinger parameters, the integral over anti-de Sitter space of the Schwinger kernels
of two bulk-to-boundary propagators from boundary points at unit separation, times the power of
the radial coordinate of an operator at infinity, is a constant times the three-point Schwinger
integrand. -/
lemma integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure (hs : 0 < s) (ht : 0 < t)
    (hΔ : d < Δ 0 + Δ 1 + Δ 2) (hu : ‖u‖ = 1) :
    ∫ p, scalarBulkToBoundarySchwingerKernel (Δ 0) u s p *
      scalarBulkToBoundarySchwingerKernel (Δ 1) 0 t p * p.1 ^ Δ 2 ∂A.volumeMeasure =
      A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 * Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2) *
        threePointSchwingerIntegrand Δ s t := by
  have hst : 0 < s + t := add_pos hs ht
  have hS : {p : ℝ × Space d | 0 < p.1} = Ioi 0 ×ˢ univ := by
    ext p
    simp
  have hf : ∀ p ∈ {p : ℝ × Space d | 0 < p.1}, (A.radius / p.1) ^ (d + 1) •
      (scalarBulkToBoundarySchwingerKernel (Δ 0) u s p *
        scalarBulkToBoundarySchwingerKernel (Δ 1) 0 t p * p.1 ^ Δ 2) =
      (A.radius ^ (d + 1) * s ^ (Δ 0 - 1) * t ^ (Δ 1 - 1) *
        (p.1 ^ (Δ 0 + Δ 1 + Δ 2 - d - 1) * exp (-(s + t) * p.1 ^ (2 : ℝ)))) *
        exp (-(s * ‖p.2 - u‖ ^ 2 + t * ‖p.2 - 0‖ ^ 2)) := by
    intro p hp
    have hz : 0 < p.1 := hp
    have hpow : p.1 ^ (Δ 0 + Δ 1 + Δ 2 - d - 1) =
        p.1 ^ Δ 0 * p.1 ^ Δ 1 * p.1 ^ Δ 2 / p.1 ^ (d + 1) := by
      rw [← Real.rpow_add hz, ← Real.rpow_add hz, ← Real.rpow_natCast, ← Real.rpow_sub hz]
      congr 1
      push_cast
      ring
    have hexp : exp (-(s * (p.1 ^ 2 + ‖p.2 - u‖ ^ 2))) * exp (-(t * (p.1 ^ 2 + ‖p.2 - 0‖ ^ 2))) =
        exp (-(s + t) * p.1 ^ (2 : ℝ)) * exp (-(s * ‖p.2 - u‖ ^ 2 + t * ‖p.2 - 0‖ ^ 2)) := by
      rw [← Real.exp_add, ← Real.exp_add, Real.rpow_two]
      ring_nf
    rw [scalarBulkToBoundarySchwingerKernel_eq, scalarBulkToBoundarySchwingerKernel_eq, hpow,
      smul_eq_mul, div_pow]
    linear_combination (A.radius ^ (d + 1) / p.1 ^ (d + 1) * p.1 ^ Δ 0 * s ^ (Δ 0 - 1) *
      p.1 ^ Δ 1 * t ^ (Δ 1 - 1) * p.1 ^ Δ 2) * hexp
  rw [A.integral_volumeMeasure, setIntegral_congr_fun
    (measurableSet_lt measurable_const measurable_fst) hf, hS, Measure.volume_eq_prod]
  refine (setIntegral_prod_mul (fun z : ℝ => A.radius ^ (d + 1) * s ^ (Δ 0 - 1) * t ^ (Δ 1 - 1) *
    (z ^ (Δ 0 + Δ 1 + Δ 2 - d - 1) * exp (-(s + t) * z ^ (2 : ℝ))))
    (fun x : Space d => exp (-(s * ‖x - u‖ ^ 2 + t * ‖x - 0‖ ^ 2))) (Ioi 0) univ).trans ?_
  rw [Measure.restrict_univ, integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by linarith) hst,
    GaussianFourier.integral_rexp_neg_mul_sq_norm_sub_add_mul_sq_norm_sub hst, sub_zero, hu,
    Space.finrank_eq_dim, threePointSchwingerIntegrand_eq, Real.div_rpow pi_pos.le hst.le,
    show -(Δ 0 + Δ 1 + Δ 2) / 2 = -(Δ 0 + Δ 1 + Δ 2 - d - 1 + 1) / 2 + -(d / 2 : ℝ) by ring,
    Real.rpow_add hst, Real.rpow_neg hst.le (d / 2 : ℝ)]
  ring_nf

/-- At fixed Schwinger parameters, the integral over anti-de Sitter space of the Schwinger kernels
of two bulk-to-boundary propagators from boundary points at unit separation, times the power of
the radial coordinate of an operator at infinity, is positive. -/
lemma integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure_pos (hs : 0 < s) (ht : 0 < t)
    (hΔ : d < Δ 0 + Δ 1 + Δ 2) (hu : ‖u‖ = 1) :
    0 < ∫ p, scalarBulkToBoundarySchwingerKernel (Δ 0) u s p *
      scalarBulkToBoundarySchwingerKernel (Δ 1) 0 t p * p.1 ^ Δ 2 ∂A.volumeMeasure := by
  rw [A.integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure hs ht hΔ hu]
  exact mul_pos (mul_pos (by have := A.radius_pos; positivity) (Gamma_pos_of_pos (by linarith)))
    (threePointSchwingerIntegrand_pos Δ hs ht)

/-!

## D. The diagram as an integral over the Schwinger parameters

-/

/-- Up to constant factors, the integral over anti-de Sitter space of the integrand of the
three-point Witten diagram, with its third operator at infinity and the other two at unit
separation, is the integral of the three-point Schwinger integrand over the two Schwinger
parameters. -/
lemma lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand
    (h₀ : 0 < Δ 0) (h₁ : 0 < Δ 1) (hΔ : d < Δ 0 + Δ 1 + Δ 2) (hu : ‖u‖ = 1) :
    ∫⁻ p, ENNReal.ofReal (Gamma (Δ 0) * Gamma (Δ 1) *
      (scalarBulkToBoundaryPropagator (Δ 0) u p * scalarBulkToBoundaryPropagator (Δ 1) 0 p *
        p.1 ^ Δ 2)) ∂A.volumeMeasure =
      ∫⁻ q in Ioi 0 ×ˢ Ioi 0, ENNReal.ofReal (A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 *
        Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2) * threePointSchwingerIntegrand Δ q.1 q.2) := by
  have hQ : MeasurableSet (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) := measurableSet_Ioi.prod measurableSet_Ioi
  have hW {p : ℝ × Space d} {q : ℝ × ℝ} (hp : 0 < p.1) (hq : q ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)) :
      0 ≤ scalarBulkToBoundarySchwingerKernel (Δ 0) u q.1 p *
        scalarBulkToBoundarySchwingerKernel (Δ 1) 0 q.2 p * p.1 ^ Δ 2 :=
    mul_nonneg (mul_nonneg
      (scalarBulkToBoundarySchwingerKernel_nonneg _ _ (le_of_lt hq.1) hp.le)
      (scalarBulkToBoundarySchwingerKernel_nonneg _ _ (le_of_lt hq.2) hp.le)) (rpow_nonneg hp.le _)
  have hswap := lintegral_lintegral_swap (μ := A.volumeMeasure)
    (ν := volume.restrict (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)))
    (f := fun p q => ENNReal.ofReal (scalarBulkToBoundarySchwingerKernel (Δ 0) u q.1 p *
      scalarBulkToBoundarySchwingerKernel (Δ 1) 0 q.2 p * p.1 ^ Δ 2))
    (by
      refine Measurable.aemeasurable ?_
      simp only [Function.uncurry_def]
      fun_prop)
  refine Eq.trans (lintegral_congr_ae ?_) (hswap.trans (setLIntegral_congr_fun hQ fun q hq => ?_))
  · filter_upwards [A.ae_volumeMeasure_pos] with p hp
    rw [← integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi h₀ h₁ (Δ 2) u 0 hp]
    exact ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero
      (integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi_pos h₀ h₁ (Δ 2) u 0 hp).ne')
      ((ae_restrict_mem hQ).mono fun q hq => hW hp hq)
  · rw [← A.integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure hq.1 hq.2 hΔ hu]
    exact (ofReal_integral_eq_lintegral_ofReal (.of_integral_ne_zero
      (A.integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure_pos hq.1 hq.2 hΔ hu).ne')
      (A.ae_volumeMeasure_pos.mono fun p hp => hW hp hq)).symm

/-- The three-point Witten diagram with its third operator at infinity and the other two at unit
separation is a constant times the integral of the three-point Schwinger integrand over the two
Schwinger parameters. If that integral diverges, both sides are zero in Lean. -/
lemma threePointWittenDiagramAtInfinity_eq_integral_threePointSchwingerIntegrand
    (h₀ : 0 < Δ 0) (h₁ : 0 < Δ 1) (hΔ : d < Δ 0 + Δ 1 + Δ 2) (hu : ‖u‖ = 1) :
    Gamma (Δ 0) * Gamma (Δ 1) * A.threePointWittenDiagramAtInfinity Δ u 0 =
      A.radius ^ (d + 1) * π ^ (d / 2 : ℝ) / 2 * Gamma ((Δ 0 + Δ 1 + Δ 2 - d) / 2) *
        ∫ q in Ioi 0 ×ˢ Ioi 0, threePointSchwingerIntegrand Δ q.1 q.2 := by
  rw [A.threePointWittenDiagramAtInfinity_eq, ← integral_const_mul, ← integral_const_mul,
    integral_eq_lintegral_of_nonneg_ae
      (A.ae_volumeMeasure_pos.mono fun p hp =>
        (integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi_pos
          h₀ h₁ (Δ 2) u 0 hp).le.trans_eq
          (integral_scalarBulkToBoundarySchwingerKernel_mul_prod_Ioi h₀ h₁ (Δ 2) u 0 hp))
      (by fun_prop),
    integral_eq_lintegral_of_nonneg_ae
      ((ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)).mono fun q hq =>
        (A.integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure_pos
          hq.1 hq.2 hΔ hu).le.trans_eq
          (A.integral_scalarBulkToBoundarySchwingerKernel_mul_volumeMeasure hq.1 hq.2 hΔ hu))
      (by fun_prop)]
  exact congrArg ENNReal.toReal
    (A.lintegral_scalarBulkToBoundaryPropagator_mul_eq_lintegral_threePointSchwingerIntegrand
      h₀ h₁ hΔ hu)

end EuclideanAdS
