/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
/-!

# The Euclidean scalar propagator

## i. Overview

At fixed momentum a scalar line contributes the reciprocal of its denominator.
Keeping the momentum dependence implicit lets us combine lines with different masses
and momentum shifts using the same Feynman parameter formula.

In position space the denominator of a massless line is the squared distance between its two
ends. The propagator then has a pole where the ends meet, and in more than two dimensions
this pole is integrable.

## ii. Key results

- `FeynmanParametrisation.scalarPropagator` gives the factor for a single line.
- `FeynmanParametrisation.lintegral_Ioi_scalarPropagator_add_mul_pow` integrates, over one
  positive Feynman parameter, a power of a propagator whose denominator is linear in it.
- `FeynmanParametrisation.integrableOn_scalarPropagator_norm_sub_sq_ball` is the integrability
  of the pole of the massless propagator in position space.

## iii. Table of contents

- A. Scalar propagator at fixed momentum
- B. Integrating over one Feynman parameter
- C. The pole of the massless propagator in position space

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.3, equation (2.171).
  <https://arxiv.org/pdf/2201.03593#page=47>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace FeynmanParametrisation

/-!

## A. Scalar propagator at fixed momentum

-/

/-- The Euclidean scalar propagator at fixed momentum with denominator `A`,
typically the squared momentum plus the squared mass. -/
def scalarPropagator (A : ℝ) : ℝ := A⁻¹

lemma scalarPropagator_eq_inv (A : ℝ) : scalarPropagator A = A⁻¹ := rfl

@[simp]
lemma scalarPropagator_one : scalarPropagator 1 = 1 := inv_one

/-- The Euclidean scalar propagator with a nonnegative denominator is nonnegative. -/
lemma scalarPropagator_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ scalarPropagator A :=
  inv_nonneg.mpr hA

@[fun_prop]
lemma measurable_scalarPropagator : Measurable scalarPropagator := measurable_inv

/-!

## B. Integrating over one Feynman parameter

-/

variable {A B : ℝ}

/-- Integrating, over all positive values of the Feynman parameter, the `(n + 2)`-th power of
the propagator whose denominator is `B` plus the Feynman parameter times `A` gives the
propagator with denominator `A`, divided by `n + 1`, times the `(n + 1)`-th power of the
propagator with denominator `B`. -/
lemma lintegral_Ioi_scalarPropagator_add_mul_pow (hA : 0 < A) (hB : 0 < B) (n : ℕ) :
    ∫⁻ x in Ioi 0, ENNReal.ofReal (scalarPropagator (B + x * A) ^ (n + 2)) =
      ENNReal.ofReal (scalarPropagator A / (n + 1)) *
        ENNReal.ofReal (scalarPropagator B ^ (n + 1)) := by
  simp only [scalarPropagator_eq_inv]
  let g : ℝ → ℝ := fun x => -(((n + 1 : ℝ) * A)⁻¹ * ((B + x * A) ^ (n + 1))⁻¹)
  have hd : ∀ x ∈ Ici (0 : ℝ), HasDerivAt g ((B + x * A)⁻¹ ^ (n + 2)) x := by
    intro x hx
    have hpos : 0 < B + x * A := add_pos_of_pos_of_nonneg hB (mul_nonneg hx hA.le)
    have h1 : HasDerivAt (fun y : ℝ => B + y * A) A x := by
      simpa using ((hasDerivAt_id x).mul_const A).const_add B
    convert (((h1.fun_pow (n + 1)).fun_inv (pow_ne_zero _ hpos.ne')).const_mul
      (((n + 1 : ℝ) * A)⁻¹)).neg using 1
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, inv_pow]
    field_simp
    ring
  have hnn : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ (B + x * A)⁻¹ ^ (n + 2) := fun x hx =>
    pow_nonneg (inv_nonneg.mpr (add_pos hB (mul_pos hx hA)).le) _
  have hlim : Tendsto g atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => (B + x * A) ^ (n + 1)) atTop atTop :=
      (tendsto_pow_atTop (Nat.succ_ne_zero n)).comp
        (tendsto_atTop_add_const_left _ B (tendsto_id.atTop_mul_const hA))
    simpa [g] using (h1.inv_tendsto_atTop.const_mul (((n + 1 : ℝ) * A)⁻¹)).neg
  rw [← ENNReal.ofReal_mul (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_deriv_of_nonneg' hd hnn hlim)
      (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    integral_Ioi_of_hasDerivAt_of_nonneg' hd hnn hlim]
  congr 1
  simp only [g, zero_mul, add_zero, zero_sub, neg_neg, inv_pow]
  field_simp

/-!

## C. The pole of the massless propagator in position space

-/

/-- In more than two dimensions, the massless scalar propagator in position space is
integrable over any ball centred at its pole `c`. -/
lemma integrableOn_scalarPropagator_norm_sub_sq_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] (hE : 2 < Module.finrank ℝ E) (c : E) (δ : ℝ) :
    IntegrableOn (fun X => scalarPropagator (‖X - c‖ ^ 2)) (Metric.ball c δ) μ := by
  have h0 : IntegrableOn (fun X : E => scalarPropagator (‖X‖ ^ 2)) (Metric.ball 0 δ) μ :=
    integrableOn_ball_of_norm_le_rpow (C := 1) (α := 2) (by omega) (by exact_mod_cast hE)
      (ae_of_all _ fun X => by
        rw [Real.norm_of_nonneg (scalarPropagator_nonneg (by positivity)), one_mul,
          Real.rpow_neg (norm_nonneg X), Real.rpow_two, scalarPropagator_eq_inv])
      (Measurable.aestronglyMeasurable (by fun_prop))
  have h := ((measurePreserving_sub_right μ c).integrableOn_comp_preimage
    (MeasurableEquiv.subRight c).measurableEmbedding).mpr h0
  rwa [show (fun X : E => X - c) ⁻¹' Metric.ball 0 δ = Metric.ball c δ by
    ext X; simp [Metric.mem_ball, dist_eq_norm]] at h

end FeynmanParametrisation
