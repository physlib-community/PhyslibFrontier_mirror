/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.EnergyDensity
/-!

# Static energy and the Bogomolny bound in φ⁴ theory

## i. Overview

For a continuously differentiable field on the line, finite energy means that
its static energy density is integrable. The Bogomolny bound depends only on
the limiting field values at spatial infinity. The field need not be monotone
or stay between the vacua. Saturation requires one choice of sign on the whole line.

## ii. Key results

- `ScalarField.PhiFour.bogomolny_bound` bounds the energy from below.
- `ScalarField.PhiFour.bogomolny_saturation_iff` characterizes saturation.

## iii. Table of contents

- A. Static energy
- B. Completing the square
- C. The boundary term
- D. The Bogomolny bound and saturation

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [section 2](https://arxiv.org/pdf/2009.00355#page=4), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Filter Topology MeasureTheory

variable (P : PhiFour) {φ : ℝ → ℝ}

/-!

## A. Static energy

-/

/-- The total static energy on the line for a differentiable field with integrable
energy density. The integral defaults to zero for nonintegrable densities. -/
def energy (φ : ℝ → ℝ) : ℝ := ∫ x, P.energyDensity φ x

/-- The total static energy is nonnegative. -/
lemma energy_nonneg (φ : ℝ → ℝ) : 0 ≤ P.energy φ :=
  integral_nonneg (P.energyDensity_nonneg φ)

/-!

## B. Completing the square

-/

/-- The signed cross term in the Bogomolny decomposition before choosing an orientation. -/
def crossTerm (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.sqrt (2 * P.potential (φ x)) * deriv φ x

lemma continuous_crossTerm (hφ : ContDiff ℝ 1 φ) : Continuous (P.crossTerm φ) :=
  (P.continuous_sqrt_two_mul_potential.comp hφ.continuous).mul (hφ.continuous_deriv le_rfl)

/-- The excess of the static energy density over the signed Bogomolny cross term
is half the squared deviation from the first-order equation for the chosen orientation. -/
lemma energyDensity_sub_mul_crossTerm (φ : ℝ → ℝ) (x : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    P.energyDensity φ x - s * P.crossTerm φ x =
      (deriv φ x - s * Real.sqrt (2 * P.potential (φ x))) ^ 2 / 2 := by
  have h : 0 ≤ 2 * P.potential (φ x) := mul_nonneg (by norm_num) (P.potential_nonneg _)
  rw [energyDensity, crossTerm, sub_sq, mul_pow, hs, Real.sq_sqrt h]
  ring

lemma mul_crossTerm_le_energyDensity (φ : ℝ → ℝ) (x : ℝ) {s : ℝ} (hs : s ^ 2 = 1) :
    s * P.crossTerm φ x ≤ P.energyDensity φ x := by
  rw [← sub_nonneg, P.energyDensity_sub_mul_crossTerm φ x hs]
  positivity

/-- The magnitude of the Bogomolny cross term cannot exceed the static energy density. -/
lemma abs_crossTerm_le_energyDensity (φ : ℝ → ℝ) (x : ℝ) :
    |P.crossTerm φ x| ≤ P.energyDensity φ x := by
  rw [abs_le]
  constructor
  · simpa using neg_le_neg (P.mul_crossTerm_le_energyDensity φ x (s := -1) (by norm_num))
  · simpa using P.mul_crossTerm_le_energyDensity φ x (s := 1) (by norm_num)

lemma integrable_crossTerm (hφ : ContDiff ℝ 1 φ) (hE : Integrable (P.energyDensity φ)) :
    Integrable (P.crossTerm φ) := by
  refine hE.mono' (P.continuous_crossTerm hφ).aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  rw [Real.norm_eq_abs]
  exact P.abs_crossTerm_le_energyDensity φ x

/-- The total static energy equals the spatial integral of the signed Bogomolny cross term
exactly when the field obeys the corresponding first-order equation everywhere. -/
lemma energy_eq_mul_integral_crossTerm_iff (hφ : ContDiff ℝ 1 φ)
    (hE : Integrable (P.energyDensity φ)) {s : ℝ} (hs : s ^ 2 = 1) :
    P.energy φ = s * ∫ x, P.crossTerm φ x ↔
      ∀ x, deriv φ x = s * Real.sqrt (2 * P.potential (φ x)) := by
  have hle := Eventually.of_forall (f := ae (volume : Measure ℝ))
    (fun x => P.mul_crossTerm_le_energyDensity φ x hs)
  rw [energy, ← integral_const_mul, eq_comm,
    integral_eq_iff_of_ae_le ((P.integrable_crossTerm hφ hE).const_mul s) hE hle]
  have heq (x : ℝ) : s * P.crossTerm φ x = P.energyDensity φ x ↔
      deriv φ x = s * Real.sqrt (2 * P.potential (φ x)) := by
    rw [eq_comm, ← sub_eq_zero, P.energyDensity_sub_mul_crossTerm φ x hs]
    simp [sub_eq_zero]
  constructor
  · intro h x
    exact (heq x).mp (congrFun (Measure.eq_of_ae_eq h
      (continuous_const.mul (P.continuous_crossTerm hφ)) (P.continuous_energyDensity hφ)) x)
  · exact fun h => Eventually.of_forall fun x => (heq x).mpr (h x)

/-!

## C. The boundary term

-/

/-- The integrated Bogomolny cross term is the oriented field-space integral of the
square root of twice the potential between the asymptotic field values. -/
lemma integral_crossTerm (hφ : ContDiff ℝ 1 φ) (hE : Integrable (P.energyDensity φ))
    {a b : ℝ} (ha : Tendsto φ atBot (𝓝 a)) (hb : Tendsto φ atTop (𝓝 b)) :
    ∫ x, P.crossTerm φ x = ∫ u in a..b, Real.sqrt (2 * P.potential u) := by
  let F := fun v => ∫ u in a..v, Real.sqrt (2 * P.potential u)
  have hc := P.continuous_sqrt_two_mul_potential
  have hd (v : ℝ) : HasDerivAt F (Real.sqrt (2 * P.potential v)) v :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hcomp (x : ℝ) : HasDerivAt (F ∘ φ) (P.crossTerm φ x) x :=
    (hd (φ x)).comp x ((hφ.differentiable one_ne_zero) x).hasDerivAt
  rw [integral_of_hasDerivAt_of_tendsto hcomp (P.integrable_crossTerm hφ hE)
    (hF.continuousAt.tendsto.comp ha) (hF.continuousAt.tendsto.comp hb)]
  simp [F]

/-!

## D. The Bogomolny bound and saturation

-/

/-- The static energy is bounded below by the absolute value of the field-space integral
of the square root of twice the potential between the asymptotic field values. -/
lemma bogomolny_bound (hφ : ContDiff ℝ 1 φ) (hE : Integrable (P.energyDensity φ))
    {a b : ℝ} (ha : Tendsto φ atBot (𝓝 a)) (hb : Tendsto φ atTop (𝓝 b)) :
    |∫ u in a..b, Real.sqrt (2 * P.potential u)| ≤ P.energy φ := by
  rw [← P.integral_crossTerm hφ hE ha hb]
  exact (abs_integral_le_integral_abs).trans
    (integral_mono (P.integrable_crossTerm hφ hE).abs hE (P.abs_crossTerm_le_energyDensity φ))

/-- A finite-energy profile saturates the Bogomolny bound exactly when it solves
the first-order equation with a single sign throughout space. -/
lemma bogomolny_saturation_iff (hφ : ContDiff ℝ 1 φ) (hE : Integrable (P.energyDensity φ))
    {a b : ℝ} (ha : Tendsto φ atBot (𝓝 a)) (hb : Tendsto φ atTop (𝓝 b)) :
    P.energy φ = |∫ u in a..b, Real.sqrt (2 * P.potential u)| ↔
      (∀ x, deriv φ x = Real.sqrt (2 * P.potential (φ x))) ∨
      (∀ x, deriv φ x = -Real.sqrt (2 * P.potential (φ x))) := by
  rw [← P.integral_crossTerm hφ hE ha hb]
  have hp := P.energy_eq_mul_integral_crossTerm_iff hφ hE (s := 1) (by norm_num)
  have hn := P.energy_eq_mul_integral_crossTerm_iff hφ hE (s := -1) (by norm_num)
  simp only [one_mul, neg_one_mul] at hp hn
  rw [← hp, ← hn, ← abs_of_nonneg (P.energy_nonneg φ), abs_eq_abs,
    abs_of_nonneg (P.energy_nonneg φ)]

end ScalarField.PhiFour
