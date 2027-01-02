/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.Space.Integrals.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.SchwingerKernel
/-!

# Loop momentum integral of a scalar propagator power

## i. Overview

The momentum integral before normalising the loop measure contains a factor of
π to half the dimension from the Gaussian integral.

## ii. Key results

- `integral_scalarPropagator_pow_mul_Gamma` evaluates the integral with its gamma factor.
- `integrable_scalarPropagator_pow` gives absolute convergence.
- `lintegral_scalarPropagator_norm_sub_sq_add_pow_four` evaluates the integral of the fourth
  power in four dimensions.

## iii. Table of contents

- A. Momentum integral and convergence
- B. The fourth power in four dimensions

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.2, Schwinger representation.
  <https://arxiv.org/pdf/2201.03593#page=43>. [ref: weinzierl_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Real

namespace FeynmanParametrisation

/-!

## A. Momentum integral and convergence

-/

variable {d n : ℕ} {Δ : ℝ}

/-- When the dimension is less than twice the propagator power, multiplying the momentum
integral of the massive scalar propagator power by the gamma function of that power gives
π raised to half the dimension times a power of the squared mass and a single gamma factor. -/
lemma integral_scalarPropagator_pow_mul_Gamma (hd : d < 2 * n) (hΔ : 0 < Δ) :
    (∫ ℓ : EuclideanSpace ℝ (Fin d), scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ n) * Gamma n =
      π ^ ((d : ℝ) / 2) * ((1 / Δ) ^ ((n : ℝ) - d / 2) * Gamma (n - d / 2)) := by
  have hn : 0 < n := by omega
  rw [← integral_integral_momentum_schwingerKernel hd hΔ,
    integral_integral_swap (integrable_schwingerKernel hd hΔ), ← integral_mul_const]
  simp_rw [integral_schwingerKernel hn hΔ]

/-- For positive squared mass, the scalar propagator power is integrable over loop momentum
when the dimension is less than twice the propagator power. -/
lemma integrable_scalarPropagator_pow (hd : d < 2 * n) (hΔ : 0 < Δ) :
    Integrable (fun ℓ : EuclideanSpace ℝ (Fin d) => scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ n) := by
  by_contra h
  have he := integral_scalarPropagator_pow_mul_Gamma hd hΔ
  rw [integral_undef h, zero_mul] at he
  have hp := schwingerGammaArgument_pos hd
  have hg := Gamma_pos_of_pos hp
  rw [schwingerGammaArgument_eq] at hg
  exact (ne_of_gt (by positivity)) he.symm

/-!

## B. The fourth power in four dimensions

-/

/-- The integral over four-dimensional Euclidean space of the fourth power of the massive
scalar propagator centred at the point `c` is `π ^ 2 / 6` divided by the square of the
squared mass `Δ`. -/
lemma lintegral_scalarPropagator_norm_sub_sq_add_pow_four (c : Space 4) (hΔ : 0 < Δ) :
    ∫⁻ X : Space 4, ENNReal.ofReal (scalarPropagator (‖X - c‖ ^ 2 + Δ) ^ 4) =
      ENNReal.ofReal (π ^ 2 / 6 * scalarPropagator Δ ^ 2) := by
  have h := integral_scalarPropagator_pow_mul_Gamma (d := 4) (n := 4) (by norm_num) hΔ
  rw [show ((4 : ℕ) : ℝ) / 2 = 2 by norm_num, show ((4 : ℕ) : ℝ) - 2 = 2 by norm_num,
    Real.rpow_two, Real.rpow_two, Nat.cast_ofNat, Real.Gamma_ofNat_eq_factorial 1,
    Real.Gamma_ofNat_eq_factorial 3] at h
  calc ∫⁻ X : Space 4, ENNReal.ofReal (scalarPropagator (‖X - c‖ ^ 2 + Δ) ^ 4)
    _ = ∫⁻ X : Space 4, ENNReal.ofReal (scalarPropagator (‖Space.basis.repr X‖ ^ 2 + Δ) ^ 4) := by
      simp only [LinearIsometryEquiv.norm_map]
      exact lintegral_sub_right_eq_self
        (fun X : Space 4 => ENNReal.ofReal (scalarPropagator (‖X‖ ^ 2 + Δ) ^ 4)) c
    _ = ∫⁻ ℓ : EuclideanSpace ℝ (Fin 4), ENNReal.ofReal (scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ 4) :=
      Space.basis.repr.measurePreserving.lintegral_comp_emb
        Space.basis.repr.toHomeomorph.measurableEmbedding
        fun ℓ => ENNReal.ofReal (scalarPropagator (‖ℓ‖ ^ 2 + Δ) ^ 4)
    _ = ENNReal.ofReal (π ^ 2 / 6 * scalarPropagator Δ ^ 2) := by
      rw [← ofReal_integral_eq_lintegral_ofReal
        (integrable_scalarPropagator_pow (by norm_num) hΔ)
        (ae_of_all _ fun ℓ => pow_nonneg (scalarPropagator_nonneg (by positivity)) 4)]
      congr 1
      rw [scalarPropagator_eq_inv]
      norm_num [Nat.factorial] at h
      linear_combination h / 6

end FeynmanParametrisation
