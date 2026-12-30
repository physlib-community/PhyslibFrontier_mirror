/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.InterferenceEnergyDensity
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ModeXEnergy

/-!

# Superposition of plane-parallel cavity modes

## i. Overview

Two standing waves in the same cavity can interfere locally. For distinct longitudinal
mode numbers the electric and magnetic interference terms each integrate to zero between
the mirrors. No time averaging or alignment of the polarizations is required.

## ii. Key results

- `PlaneParallelCavity.modeX_add_modeX_isExtrema` : vacuum Maxwell equations.
- `PlaneParallelCavity.modeX_add_modeX_satisfiesBoundaryCondition` : both mirror conditions.
- `PlaneParallelCavity.modeX_add_modeX_integral_energyDensity` : additive stored energy.

## iii. Table of contents

- A. Superposition in the cavity
- B. Spatial profiles of the interference terms
- C. Orthogonality and stored energy

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.6 (Resonant Cavities).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open Space ElectromagneticPotential PlaneMirror Real ContDiff
open scoped InnerProductSpace

variable {d : ℕ} (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) {m n : ℕ}
  (hm : m ≠ 0) (hn : n ≠ 0) (E φ F ψ : Fin d → ℝ) (t : Time)

/-!

## A. Superposition in the cavity

-/

include hm hn

/-- The sum of two cavity modes solves the vacuum Maxwell equations. -/
lemma modeX_add_modeX_isExtrema :
    IsExtrema 𝓕 (modeX 𝓕 L hL m E φ + modeX 𝓕 L hL n F ψ) 0 := by
  have h0 : ContDiff ℝ ∞ (0 : LorentzCurrentDensity d.succ) := contDiff_zero_fun
  simpa only [add_zero] using IsExtrema.add (modeX_contDiff 𝓕 hL m E φ)
    (modeX_contDiff 𝓕 hL n F ψ) h0 h0 (modeX_isExtrema 𝓕 hL hm E φ)
    (modeX_isExtrema 𝓕 hL hn F ψ)

/-- The electric field of two superposed cavity modes has no tangential component at either
cavity mirror. -/
lemma modeX_add_modeX_satisfiesBoundaryCondition :
    (normalX L hL).SatisfiesBoundaryCondition
      ((modeX 𝓕 L hL m E φ + modeX 𝓕 L hL n F ψ).electricField 𝓕.c) := by
  rw [electricField_add ((modeX_contDiff 𝓕 hL m E φ).differentiable (by simp))
    ((modeX_contDiff 𝓕 hL n F ψ).differentiable (by simp))]
  exact (modeX_satisfiesBoundaryCondition 𝓕 hL hm E φ).add
    (modeX_satisfiesBoundaryCondition 𝓕 hL hn F ψ)

/-!

## B. Spatial profiles of the interference terms

-/

/-- The electric field overlap of two cavity modes has a product of sine profiles. -/
lemma modeX_inner_electricField (x : Space d.succ) :
    ⟪(modeX 𝓕 L hL m E φ).electricField 𝓕.c t x,
      (modeX 𝓕 L hL n F ψ).electricField 𝓕.c t x⟫_ℝ =
      (4 * ∑ i, E i * F i * sin (m * π / L * 𝓕.c * t.val + φ i) *
        sin (n * π / L * 𝓕.c * t.val + ψ i)) *
        (sin (m * π / L * x 0) * sin (n * π / L * x 0)) := by
  have hk : m * π / L ≠ 0 := by positivity
  have hl : n * π / L ≠ 0 := by positivity
  simp only [modeX_def, normalX_length, PiLp.inner_apply, Fin.sum_univ_succ,
    standingWaveX_electricField_zero, standingWaveX_electricField_succ _ hk,
    standingWaveX_electricField_succ _ hl, Real.inner_apply, mul_zero, zero_add,
    Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The magnetic field contraction of two cavity modes has a product of cosine profiles. -/
lemma modeX_sum_magneticFieldMatrix_mul (x : Space d.succ) :
    (∑ i, ∑ j, (modeX 𝓕 L hL m E φ).magneticFieldMatrix 𝓕.c t x (i, j) *
      (modeX 𝓕 L hL n F ψ).magneticFieldMatrix 𝓕.c t x (i, j)) =
      (8 * ∑ i, E i / 𝓕.c * (F i / 𝓕.c) * cos (m * π / L * 𝓕.c * t.val + φ i) *
        cos (n * π / L * 𝓕.c * t.val + ψ i)) *
        (cos (m * π / L * x 0) * cos (n * π / L * x 0)) := by
  have hk : m * π / L ≠ 0 := by positivity
  have hl : n * π / L ≠ 0 := by positivity
  simp only [modeX_def, normalX_length, Fin.sum_univ_succ, magneticFieldMatrix_diag_eq_zero,
    magneticFieldMatrix_antisymm _ _ _ (Fin.succ _) 0, standingWaveX_magneticFieldMatrix_succ_succ,
    standingWaveX_magneticFieldMatrix_zero_succ _ hk,
    standingWaveX_magneticFieldMatrix_zero_succ _ hl, mul_zero, Finset.sum_const_zero,
    zero_add, add_zero, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-!

## C. Orthogonality and stored energy

-/

variable (hmn : m ≠ n) {p : ℝ → Space d.succ} (hp : ∀ s, p s 0 = s)

include hmn hp

/-- Distinct longitudinal cavity modes are spatially orthogonal in both the electric
and magnetic fields. -/
lemma modeX_orthogonal :
    (∫ s in -L..0, ⟪(modeX 𝓕 L hL m E φ).electricField 𝓕.c t (p s),
      (modeX 𝓕 L hL n F ψ).electricField 𝓕.c t (p s)⟫_ℝ) = 0 ∧
    (∫ s in -L..0, ∑ i, ∑ j, (modeX 𝓕 L hL m E φ).magneticFieldMatrix 𝓕.c t (p s) (i, j) *
      (modeX 𝓕 L hL n F ψ).magneticFieldMatrix 𝓕.c t (p s) (i, j)) = 0 := by
  let a := m * π / L
  let b := n * π / L
  have hab : a - b ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    exact hmn (by exact_mod_cast mul_right_cancel₀ pi_ne_zero ((div_left_inj₀ hL.ne').mp h))
  have hcos (k : ℝ) (hk : k ≠ 0) (hs : sin (k * L) = 0) :
      (∫ s in -L..0, cos (k * s)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left cos hk, integral_cos, mul_zero, mul_neg,
      sin_zero, sin_neg, hs, neg_zero, sub_zero, smul_zero]
  have ha : sin (a * L) = 0 := by simp [a, div_mul_cancel₀ _ hL.ne', sin_nat_mul_pi]
  have hb : sin (b * L) = 0 := by simp [b, div_mul_cancel₀ _ hL.ne', sin_nat_mul_pi]
  have hsub := hcos (a - b) hab (by rw [sub_mul, sin_sub, ha, hb]; ring)
  have hadd := hcos (a + b) (by dsimp [a, b]; positivity)
    (by rw [add_mul, sin_add, ha, hb]; ring)
  have hc (k : ℝ) : IntervalIntegrable (fun s => cos (k * s)) MeasureTheory.volume (-L) 0 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hs (s : ℝ) : sin (a * s) * sin (b * s) =
      (cos ((a - b) * s) - cos ((a + b) * s)) / 2 := by
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  have ht (s : ℝ) : cos (a * s) * cos (b * s) =
      (cos ((a - b) * s) + cos ((a + b) * s)) / 2 := by
    rw [sub_mul, add_mul, cos_sub, cos_add]
    ring
  dsimp [a, b] at hs ht hsub hadd
  simp only [modeX_inner_electricField 𝓕 hL hm hn, modeX_sum_magneticFieldMatrix_mul 𝓕 hL hm hn,
    hp, intervalIntegral.integral_const_mul]
  constructor
  · simp only [hs, intervalIntegral.integral_div, intervalIntegral.integral_sub (hc _) (hc _),
      hsub, hadd, sub_zero, zero_div, mul_zero]
  · simp only [ht, intervalIntegral.integral_div, intervalIntegral.integral_add (hc _) (hc _),
      hsub, hadd, add_zero, zero_div, mul_zero]

omit hmn in
lemma modeX_intervalIntegrable_interferenceEnergyDensity :
    IntervalIntegrable (fun s => interferenceEnergyDensity 𝓕 (modeX 𝓕 L hL m E φ)
      (modeX 𝓕 L hL n F ψ) t (p s)) MeasureTheory.volume (-L) 0 := by
  simp only [interferenceEnergyDensity_def, modeX_inner_electricField 𝓕 hL hm hn,
    modeX_sum_magneticFieldMatrix_mul 𝓕 hL hm hn, hp]
  exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- The interference energy per unit mirror area of distinct longitudinal modes vanishes. -/
lemma modeX_integral_interferenceEnergyDensity :
    (∫ s in -L..0, interferenceEnergyDensity 𝓕 (modeX 𝓕 L hL m E φ)
      (modeX 𝓕 L hL n F ψ) t (p s)) = 0 := by
  have hE : IntervalIntegrable (fun s => 𝓕.ε₀ *
      ⟪(modeX 𝓕 L hL m E φ).electricField 𝓕.c t (p s),
        (modeX 𝓕 L hL n F ψ).electricField 𝓕.c t (p s)⟫_ℝ) MeasureTheory.volume (-L) 0 := by
    simp only [modeX_inner_electricField 𝓕 hL hm hn, hp]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hB : IntervalIntegrable (fun s => 1 / (2 * 𝓕.μ₀) *
      (∑ i, ∑ j, (modeX 𝓕 L hL m E φ).magneticFieldMatrix 𝓕.c t (p s) (i, j) *
        (modeX 𝓕 L hL n F ψ).magneticFieldMatrix 𝓕.c t (p s) (i, j)))
        MeasureTheory.volume (-L) 0 := by
    simp only [modeX_sum_magneticFieldMatrix_mul 𝓕 hL hm hn, hp]
    exact Continuous.intervalIntegrable (by fun_prop) _ _
  obtain ⟨he, hb⟩ := modeX_orthogonal 𝓕 hL hm hn E φ F ψ t hmn hp
  simp only [interferenceEnergyDensity_def]
  rw [intervalIntegral.integral_add hE hB, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, he, hb]
  ring

/-- The stored energy per unit mirror area of two distinct longitudinal modes is the
sum of their individual energies per unit area at every instant. -/
lemma modeX_add_modeX_integral_energyDensity :
    (∫ s in -L..0, (modeX 𝓕 L hL m E φ + modeX 𝓕 L hL n F ψ).energyDensity 𝓕 t (p s)) =
      𝓕.ε₀ * L * (∑ i, E i ^ 2) + 𝓕.ε₀ * L * (∑ i, F i ^ 2) := by
  have hu := modeX_intervalIntegrable_energyDensity 𝓕 hL hm E φ t hp
  have hv := modeX_intervalIntegrable_energyDensity 𝓕 hL hn F ψ t hp
  have hw := modeX_intervalIntegrable_interferenceEnergyDensity 𝓕 hL hm hn E φ F ψ t hp
  simp only [energyDensity_add_eq_add_interferenceEnergyDensity 𝓕 t _
    ((modeX_contDiff 𝓕 hL m E φ).differentiable (by simp))
    ((modeX_contDiff 𝓕 hL n F ψ).differentiable (by simp))]
  rw [intervalIntegral.integral_add (hu.add hv) hw, intervalIntegral.integral_add hu hv,
    modeX_integral_energyDensity 𝓕 hL hm E φ t hp, modeX_integral_energyDensity 𝓕 hL hn F ψ t hp,
    modeX_integral_interferenceEnergyDensity 𝓕 hL hm hn E φ F ψ t hmn hp, add_zero]

end Electromagnetism.PlaneParallelCavity
