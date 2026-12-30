/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Energy
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Kink
public import PhyslibFrontier.ClassicalFieldTheory.PhiFour.Mass
/-!

# Energy of the φ⁴ kink

## i. Overview

Along the increasing kink the gradient and potential contributions to the
energy density coincide. The energy accumulated between two points is a
difference of cubic polynomials in the field values. The limits at the two
vacua give a finite total energy independent of the kink center.

## ii. Key results

- `ScalarField.PhiFour.kink_saturates_bogomolny_bound` gives saturation.
- `ScalarField.PhiFour.energy_kink` gives the energy in terms of the model parameters.
- `ScalarField.PhiFour.energy_kink_eq_mass_pow_three_div` uses the vacuum mass instead.

## iii. Table of contents

- A. Local and integrated kink energy
- B. Saturation and total energy

## iv. References

* M. Lizunova and J. van Wezel, An introduction to kinks in φ⁴-theory,
  [section 2.2](https://arxiv.org/pdf/2009.00355#page=5), in rescaled units.
  [ref: lizunova_van_wezel_2020]

-/

@[expose] public noncomputable section

namespace ScalarField.PhiFour

open Filter Topology MeasureTheory

variable (P : PhiFour)

/-!

## A. Local and integrated kink energy

-/

/-- The kink energy density is the square of the spatial field gradient. -/
lemma energyDensity_kink (x₀ x : ℝ) :
    P.energyDensity (P.kink x₀) x = deriv (P.kink x₀) x ^ 2 := by
  rw [energyDensity, ← P.deriv_kink_sq_div_two_eq_potential]
  ring

/-- A primitive of the kink energy density as a function of position,
normalized to vanish at the kink center. -/
def kinkEnergyPrimitive (x₀ x : ℝ) : ℝ :=
  Real.sqrt (P.coupling / 2) *
    (P.vacuumAmplitude ^ 2 * P.kink x₀ x - P.kink x₀ x ^ 3 / 3)

lemma hasDerivAt_kinkEnergyPrimitive (x₀ x : ℝ) :
    HasDerivAt (P.kinkEnergyPrimitive x₀) (P.energyDensity (P.kink x₀) x) x := by
  have hd := P.hasDerivAt_kink x₀ x
  convert ((hd.const_mul (P.vacuumAmplitude ^ 2)).sub ((hd.pow 3).div_const 3)).const_mul
    (Real.sqrt (P.coupling / 2)) using 1
  · rfl
  rw [P.energyDensity_kink, P.deriv_kink]
  ring

lemma tendsto_kinkEnergyPrimitive (x₀ : ℝ) {l : Filter ℝ} {v : ℝ}
    (h : Tendsto (P.kink x₀) l (𝓝 v)) :
    Tendsto (P.kinkEnergyPrimitive x₀) l
      (𝓝 (Real.sqrt (P.coupling / 2) * (P.vacuumAmplitude ^ 2 * v - v ^ 3 / 3))) :=
  ((h.const_mul _).sub ((h.pow 3).div_const 3)).const_mul _

/-- Every translated kink has finite static energy. -/
lemma integrable_energyDensity_kink (x₀ : ℝ) : Integrable (P.energyDensity (P.kink x₀)) := by
  have hc := P.continuous_energyDensity (P.contDiff_one_kink x₀)
  have ht := P.tendsto_kinkEnergyPrimitive x₀ (P.tendsto_kink_atTop x₀)
  have hb := P.tendsto_kinkEnergyPrimitive x₀ (P.tendsto_kink_atBot x₀)
  have hn : Tendsto (fun r : ℝ => -r) atTop atBot := tendsto_neg_atTop_atBot
  refine integrable_of_intervalIntegral_norm_tendsto _ (fun _ => hc.integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self) hn tendsto_id ((ht.sub (hb.comp hn)).congr ?_)
  intro r
  simp only [id, Real.norm_eq_abs, abs_of_nonneg (P.energyDensity_nonneg _ _), Function.comp_apply]
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => P.hasDerivAt_kinkEnergyPrimitive x₀ x) (hc.intervalIntegrable _ _)).symm

/-!

## B. Saturation and total energy

-/

/-- The translated kink saturates the Bogomolny bound between the two vacua. -/
lemma kink_saturates_bogomolny_bound (x₀ : ℝ) :
    P.energy (P.kink x₀) =
      |∫ u in -P.vacuumAmplitude..P.vacuumAmplitude, Real.sqrt (2 * P.potential u)| :=
  (P.bogomolny_saturation_iff (P.contDiff_one_kink x₀)
    (P.integrable_energyDensity_kink x₀) (P.tendsto_kink_atBot x₀)
    (P.tendsto_kink_atTop x₀)).mpr (.inl (P.deriv_kink_eq_sqrt_two_mul_potential x₀))

/-- The kink energy scales with the square root of the coupling and the cube of
the vacuum amplitude. -/
lemma energy_kink (x₀ : ℝ) : P.energy (P.kink x₀) =
    2 * Real.sqrt 2 / 3 * Real.sqrt P.coupling * P.vacuumAmplitude ^ 3 := by
  rw [energy, integral_of_hasDerivAt_of_tendsto (P.hasDerivAt_kinkEnergyPrimitive x₀)
    (P.integrable_energyDensity_kink x₀)
    (P.tendsto_kinkEnergyPrimitive x₀ (P.tendsto_kink_atBot x₀))
    (P.tendsto_kinkEnergyPrimitive x₀ (P.tendsto_kink_atTop x₀)),
    Real.sqrt_div P.coupling_pos.le]
  field_simp
  ring_nf
  norm_num
  ring

/-- The kink energy is the cube of the small-oscillation mass divided by three
times the coupling. -/
lemma energy_kink_eq_mass_pow_three_div (x₀ : ℝ) :
    P.energy (P.kink x₀) = P.mass ^ 3 / (3 * P.coupling) := by
  rw [P.energy_kink, pow_succ P.mass 2, P.mass_sq, mass, Real.sqrt_mul (by norm_num)]
  have := P.coupling_pos
  field_simp

end ScalarField.PhiFour
