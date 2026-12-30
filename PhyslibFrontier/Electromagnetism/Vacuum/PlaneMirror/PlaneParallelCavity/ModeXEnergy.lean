/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ModeX

/-!

# Energy of a plane-parallel cavity mode

## i. Overview

An ideal plane wave fills the whole transverse plane. Instead of assigning it a finite total
energy we compute the energy per unit mirror area. We integrate the field energy density
along the cavity axis from the second mirror to the first. The fields are uniform across each
transverse plane, so only the longitudinal coordinate matters.

The electric and magnetic contributions oscillate out of phase for each polarization.
Their sum depends only on the cavity length, the permittivity and the amplitudes of the
incident wave. This fixes the classical normalization needed to compare different modes.

## ii. Key results

- `PlaneParallelCavity.modeX_integral_electricField_norm_sq` : electric energy per unit area.
- `PlaneParallelCavity.modeX_integral_magneticFieldMatrix_sq` : magnetic energy per unit area.
- `PlaneParallelCavity.modeX_integral_energyDensity` : stored energy per unit area.
- `PlaneParallelCavity.modeX_integral_energyDensity_eq` : conservation of stored energy.

## iii. Table of contents

- A. Spatial profiles of the electric and magnetic energies
- B. Energy exchange between the fields
- C. Stored energy and its conservation

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.6 (Resonant Cavities).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open Space ElectromagneticPotential PlaneMirror Real

variable {d : ℕ} (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : m ≠ 0)
  (E₀ φ : Fin d → ℝ) (t : Time)

/-!

## A. Spatial profiles of the electric and magnetic energies

-/

include hm

/-- The electric energy density of a cavity mode has a sine-squared profile along the axis. -/
lemma modeX_electricField_norm_sq (x : Space d.succ) :
    𝓕.ε₀ / 2 * ‖(modeX 𝓕 L hL m E₀ φ).electricField 𝓕.c t x‖ ^ 2 =
      (2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 * sin (m * π / L * 𝓕.c * t.val + φ i) ^ 2) *
        sin (m * π / L * x 0) ^ 2 := by
  rw [modeX_def, normalX_length, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  have hk : m * π / L ≠ 0 := by positivity
  simp only [Real.norm_eq_abs, sq_abs, standingWaveX_electricField_zero,
    standingWaveX_electricField_succ _ hk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, zero_add, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The magnetic energy density of a cavity mode has a cosine-squared profile along the axis. -/
lemma modeX_sum_magneticFieldMatrix_sq (x : Space d.succ) :
    1 / (4 * 𝓕.μ₀) * (∑ i, ∑ j, (modeX 𝓕 L hL m E₀ φ).magneticFieldMatrix 𝓕.c t x (i, j) ^ 2) =
      (2 * 𝓕.ε₀ * ∑ i, E₀ i ^ 2 * cos (m * π / L * 𝓕.c * t.val + φ i) ^ 2) *
        cos (m * π / L * x 0) ^ 2 := by
  rw [modeX_def, normalX_length, standingWaveX_sum_magneticFieldMatrix_sq]
  have hk : m * π / L ≠ 0 := by positivity
  simp only [standingWaveX_magneticFieldMatrix_zero_succ _ hk, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hc : (𝓕.c : ℝ) ≠ 0 := 𝓕.c.val_ne_zero
  field_simp
  rw [𝓕.c_sq]
  field_simp
  ring

/-!

## B. Energy exchange between the fields

-/

variable {p : ℝ → Space d.succ} (hp : ∀ s, p s 0 = s)

include hp

/-- Each polarization component of a cavity mode contributes to the
electric energy per unit mirror area
in proportion to the squared sine of its oscillation phase. -/
lemma modeX_integral_electricField_norm_sq :
    (∫ s in -L..0, 𝓕.ε₀ / 2 * ‖(modeX 𝓕 L hL m E₀ φ).electricField 𝓕.c t (p s)‖ ^ 2) =
      𝓕.ε₀ * L * ∑ i, E₀ i ^ 2 * sin (m * π / L * 𝓕.c * t.val + φ i) ^ 2 := by
  simp only [modeX_electricField_norm_sq 𝓕 hL hm, hp]
  have hk : m * π / L ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => sin x ^ 2) hk, integral_sin_sq,
    mul_zero, mul_neg, div_mul_cancel₀ _ hL.ne', sin_neg, sin_nat_mul_pi, sin_zero,
    smul_eq_mul]
  field_simp
  ring

/-- Each polarization component of a cavity mode contributes to the
magnetic energy per unit mirror area
in proportion to the squared cosine of its oscillation phase. -/
lemma modeX_integral_magneticFieldMatrix_sq :
    (∫ s in -L..0, 1 / (4 * 𝓕.μ₀) *
      ∑ i, ∑ j, (modeX 𝓕 L hL m E₀ φ).magneticFieldMatrix 𝓕.c t (p s) (i, j) ^ 2) =
      𝓕.ε₀ * L * ∑ i, E₀ i ^ 2 * cos (m * π / L * 𝓕.c * t.val + φ i) ^ 2 := by
  simp only [modeX_sum_magneticFieldMatrix_sq 𝓕 hL hm, hp]
  have hk : m * π / L ≠ 0 := by positivity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left (fun x => cos x ^ 2) hk, integral_cos_sq,
    mul_zero, mul_neg, div_mul_cancel₀ _ hL.ne', sin_neg, sin_nat_mul_pi, sin_zero,
    smul_eq_mul]
  field_simp
  ring

/-- The magnetic energy per unit mirror area in a cavity mode equals the electric energy
per unit area a quarter period later. -/
lemma modeX_integral_magneticFieldMatrix_sq_eq_integral_electricField_norm_sq_vadd :
    (∫ s in -L..0, 1 / (4 * 𝓕.μ₀) *
      ∑ i, ∑ j, (modeX 𝓕 L hL m E₀ φ).magneticFieldMatrix 𝓕.c t (p s) (i, j) ^ 2) =
      ∫ s in -L..0, 𝓕.ε₀ / 2 * ‖(modeX 𝓕 L hL m E₀ φ).electricField 𝓕.c
        (L / (2 * m * 𝓕.c) +ᵥ t) (p s)‖ ^ 2 := by
  rw [modeX_integral_magneticFieldMatrix_sq 𝓕 hL hm E₀ φ t hp,
    modeX_integral_electricField_norm_sq 𝓕 hL hm E₀ φ _ hp, Time.vadd_val]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  have hc : (𝓕.c : ℝ) ≠ 0 := 𝓕.c.val_ne_zero
  have h : m * π / L * 𝓕.c * (L / (2 * m * 𝓕.c) + t.val) + φ i =
      m * π / L * 𝓕.c * t.val + φ i + π / 2 := by
    field_simp
    ring
  rw [h, sin_add_pi_div_two]

/-!

## C. Stored energy and its conservation

-/

lemma modeX_intervalIntegrable_energyDensity :
    IntervalIntegrable (fun s => (modeX 𝓕 L hL m E₀ φ).energyDensity 𝓕 t (p s))
      MeasureTheory.volume (-L) 0 := by
  simp only [energyDensity_eq_add, modeX_electricField_norm_sq 𝓕 hL hm,
    modeX_sum_magneticFieldMatrix_sq 𝓕 hL hm, hp]
  exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The energy stored per unit mirror area in a cavity mode is the cavity length times the
vacuum permittivity times the sum of the squared incident electric amplitudes. -/
lemma modeX_integral_energyDensity :
    (∫ s in -L..0, (modeX 𝓕 L hL m E₀ φ).energyDensity 𝓕 t (p s)) =
      𝓕.ε₀ * L * ∑ i, E₀ i ^ 2 := by
  have hE :
      IntervalIntegrable (fun s =>
        𝓕.ε₀ / 2 * ‖(modeX 𝓕 L hL m E₀ φ).electricField 𝓕.c t (p s)‖ ^ 2)
        MeasureTheory.volume (-L) 0 := by
    simp only [modeX_electricField_norm_sq 𝓕 hL hm, hp]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hB :
      IntervalIntegrable (fun s => 1 / (4 * 𝓕.μ₀) *
        ∑ i, ∑ j, (modeX 𝓕 L hL m E₀ φ).magneticFieldMatrix 𝓕.c t (p s) (i, j) ^ 2)
        MeasureTheory.volume (-L) 0 := by
    simp only [modeX_sum_magneticFieldMatrix_sq 𝓕 hL hm, hp]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have h := intervalIntegral.integral_add hE hB
  rw [modeX_integral_electricField_norm_sq 𝓕 hL hm E₀ φ t hp,
    modeX_integral_magneticFieldMatrix_sq 𝓕 hL hm E₀ φ t hp, ← mul_add,
    ← Finset.sum_add_distrib] at h
  refine Eq.trans ?_ (h.trans ?_)
  · apply intervalIntegral.integral_congr
    intro s _
    exact energyDensity_eq_add _ _ _ _
  · refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
    rw [← mul_add, sin_sq_add_cos_sq, mul_one]

/-- A cavity mode conserves its energy per unit mirror area. -/
lemma modeX_integral_energyDensity_eq (t' : Time) :
    (∫ s in -L..0, (modeX 𝓕 L hL m E₀ φ).energyDensity 𝓕 t (p s)) =
      ∫ s in -L..0, (modeX 𝓕 L hL m E₀ φ).energyDensity 𝓕 t' (p s) := by
  rw [modeX_integral_energyDensity 𝓕 hL hm E₀ φ t hp,
    modeX_integral_energyDensity 𝓕 hL hm E₀ φ t' hp]

/-- A cavity mode stores positive energy per unit mirror area for any nonzero incident
amplitude vector. -/
lemma modeX_integral_energyDensity_pos (hE₀ : E₀ ≠ 0) :
    0 < ∫ s in -L..0, (modeX 𝓕 L hL m E₀ φ).energyDensity 𝓕 t (p s) := by
  rw [modeX_integral_energyDensity 𝓕 hL hm E₀ φ t hp]
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hE₀
  exact mul_pos (mul_pos 𝓕.ε₀_pos hL) (Finset.sum_pos' (fun j _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero hi⟩)

/-- For a fixed cavity, the stored energy per unit mirror area determines the squared norm
of a mode’s incident electric amplitude regardless of the mode number or polarization phases. -/
lemma modeX_integral_energyDensity_eq_iff (u : ℝ) :
    (∫ s in -L..0, (modeX 𝓕 L hL m E₀ φ).energyDensity 𝓕 t (p s)) = u ↔
      ∑ i, E₀ i ^ 2 = u / (𝓕.ε₀ * L) := by
  rw [modeX_integral_energyDensity 𝓕 hL hm E₀ φ t hp,
    eq_div_iff (mul_pos 𝓕.ε₀_pos hL).ne', mul_comm (𝓕.ε₀ * L)]

end Electromagnetism.PlaneParallelCavity
