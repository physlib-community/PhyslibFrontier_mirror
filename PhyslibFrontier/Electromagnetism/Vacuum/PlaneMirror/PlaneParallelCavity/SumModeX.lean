/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.PlaneParallelCavity.ModeXSuperposition

/-!

# Finite superpositions of longitudinal cavity modes

## i. Overview

A finite set of positive longitudinal mode numbers selects the resonances excited
between two parallel mirrors. Each resonance can have its own amplitude and phase
for each transverse component. The stored energy per unit area is independent of
all these phases, even without averaging over time.

## ii. Key results

- `PlaneParallelCavity.sum_modeX_isExtrema` : vacuum Maxwell equations.
- `PlaneParallelCavity.sum_modeX_satisfiesBoundaryCondition` : both mirror conditions.
- `PlaneParallelCavity.sum_modeX_integral_energyDensity` : stored energy per unit area.

## iii. Table of contents

- A. Maxwell equations and boundary conditions
- B. Interference and stored energy

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 8.6 (Resonant Cavities).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism.PlaneParallelCavity

open ElectromagneticPotential ContDiff

variable {d : ℕ} (𝓕 : FreeSpace) {L : ℝ} (hL : 0 < L) {S : Finset ℕ}
  (hS : 0 ∉ S) (E φ : ℕ → Fin d → ℝ)

/-!

## A. Maxwell equations and boundary conditions

-/

lemma sum_modeX_contDiff (S : Finset ℕ) :
    ContDiff ℝ ∞ (∑ m ∈ S, modeX 𝓕 L hL m (E m) (φ m)).val := by
  rw [sum_val, Finset.sum_fn]
  exact ContDiff.sum fun m _ => modeX_contDiff 𝓕 hL m (E m) (φ m)

include hS

/-- A finite superposition of cavity modes solves the vacuum Maxwell equations. -/
lemma sum_modeX_isExtrema :
    IsExtrema 𝓕 (∑ m ∈ S, modeX 𝓕 L hL m (E m) (φ m)) 0 := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isExtrema_zero 𝓕
  | @insert m S hm ih =>
    simp only [Finset.mem_insert, not_or] at hS
    rw [Finset.sum_insert hm]
    have h0 : ContDiff ℝ ∞ (0 : LorentzCurrentDensity d.succ) := contDiff_zero_fun
    simpa only [add_zero] using IsExtrema.add (modeX_contDiff 𝓕 hL m (E m) (φ m))
      (sum_modeX_contDiff 𝓕 hL E φ S) h0 h0
      (modeX_isExtrema 𝓕 hL (Ne.symm hS.1) (E m) (φ m)) (ih hS.2)

/-- A finite superposition of cavity modes has no tangential electric field at either mirror. -/
lemma sum_modeX_satisfiesBoundaryCondition :
    (normalX L hL).SatisfiesBoundaryCondition
      ((∑ m ∈ S, modeX 𝓕 L hL m (E m) (φ m)).electricField 𝓕.c) := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, electricField_zero_potential]
    constructor <;> intro t x hx v hv <;> simp
  | @insert m S hm ih =>
    simp only [Finset.mem_insert, not_or] at hS
    rw [Finset.sum_insert hm, electricField_add
      ((modeX_contDiff 𝓕 hL m (E m) (φ m)).differentiable (by simp))
      ((sum_modeX_contDiff 𝓕 hL E φ S).differentiable (by simp))]
    exact (modeX_satisfiesBoundaryCondition 𝓕 hL (Ne.symm hS.1) (E m) (φ m)).add (ih hS.2)

/-!

## B. Interference and stored energy

-/

variable (t : Time) {p : ℝ → Space d.succ} (hp : ∀ s, p s 0 = s)

include hp

/-- A cavity mode whose longitudinal number is absent from a finite superposition contributes
no net interference
energy per unit area with that superposition. -/
lemma modeX_sum_modeX_integral_interferenceEnergyDensity {m : ℕ} (hm : m ≠ 0) (h : m ∉ S) :
    (∫ s in -L..0, interferenceEnergyDensity 𝓕 (modeX 𝓕 L hL m (E m) (φ m))
      (∑ n ∈ S, modeX 𝓕 L hL n (E n) (φ n)) t (p s)) = 0 := by
  have hd (n) (_ : n ∈ S) := (modeX_contDiff 𝓕 hL n (E n) (φ n)).differentiable (by simp)
  have hi (n) (hn : n ∈ S) := modeX_intervalIntegrable_interferenceEnergyDensity 𝓕 hL hm
    (ne_of_mem_of_not_mem hn hS) (E m) (φ m) (E n) (φ n) t hp
  simp only [interferenceEnergyDensity_sum_right 𝓕 _ _ _ S _ hd]
  rw [intervalIntegral.integral_finsetSum hi]
  exact Finset.sum_eq_zero fun n hn => modeX_integral_interferenceEnergyDensity 𝓕 hL hm
    (ne_of_mem_of_not_mem hn hS) (E m) (φ m) (E n) (φ n) t (ne_of_mem_of_not_mem hn h).symm hp

lemma modeX_sum_modeX_intervalIntegrable_interferenceEnergyDensity {m : ℕ} (hm : m ≠ 0) :
    IntervalIntegrable (fun s => interferenceEnergyDensity 𝓕 (modeX 𝓕 L hL m (E m) (φ m))
      (∑ n ∈ S, modeX 𝓕 L hL n (E n) (φ n)) t (p s)) MeasureTheory.volume (-L) 0 := by
  have hd (n) (_ : n ∈ S) := (modeX_contDiff 𝓕 hL n (E n) (φ n)).differentiable (by simp)
  simp only [interferenceEnergyDensity_sum_right 𝓕 _ _ _ S _ hd]
  simpa only [Finset.sum_fn] using IntervalIntegrable.sum S fun n hn =>
    modeX_intervalIntegrable_interferenceEnergyDensity
    𝓕 hL hm (ne_of_mem_of_not_mem hn hS) (E m) (φ m) (E n) (φ n) t hp

lemma sum_modeX_intervalIntegrable_energyDensity :
    IntervalIntegrable (fun s => (∑ m ∈ S, modeX 𝓕 L hL m (E m) (φ m)).energyDensity
      𝓕 t (p s)) MeasureTheory.volume (-L) 0 := by
  induction S using Finset.induction_on with
  | empty => simp [energyDensity_def]
  | @insert m S hm ih =>
    simp only [Finset.mem_insert, not_or] at hS
    simp only [Finset.sum_insert hm, energyDensity_add_eq_add_interferenceEnergyDensity 𝓕 t _
      ((modeX_contDiff 𝓕 hL m (E m) (φ m)).differentiable (by simp))
      ((sum_modeX_contDiff 𝓕 hL E φ S).differentiable (by simp))]
    exact ((modeX_intervalIntegrable_energyDensity 𝓕 hL (Ne.symm hS.1) (E m) (φ m) t hp).add
      (ih hS.2)).add (modeX_sum_modeX_intervalIntegrable_interferenceEnergyDensity
        𝓕 hL hS.2 E φ t hp (Ne.symm hS.1))

/-- The stored energy per unit mirror area of a finite superposition of distinct longitudinal
modes is the sum of their individual energies per unit area. -/
lemma sum_modeX_integral_energyDensity :
    (∫ s in -L..0, (∑ m ∈ S, modeX 𝓕 L hL m (E m) (φ m)).energyDensity 𝓕 t (p s)) =
      ∑ m ∈ S, 𝓕.ε₀ * L * ∑ i, E m i ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp [energyDensity_def]
  | @insert m S hm ih =>
    simp only [Finset.mem_insert, not_or] at hS
    have hu := modeX_intervalIntegrable_energyDensity 𝓕 hL (Ne.symm hS.1) (E m) (φ m) t hp
    have hv := sum_modeX_intervalIntegrable_energyDensity 𝓕 hL hS.2 E φ t hp
    have hw := modeX_sum_modeX_intervalIntegrable_interferenceEnergyDensity
      𝓕 hL hS.2 E φ t hp (Ne.symm hS.1)
    simp only [Finset.sum_insert hm, energyDensity_add_eq_add_interferenceEnergyDensity 𝓕 t _
      ((modeX_contDiff 𝓕 hL m (E m) (φ m)).differentiable (by simp))
      ((sum_modeX_contDiff 𝓕 hL E φ S).differentiable (by simp))]
    rw [intervalIntegral.integral_add (hu.add hv) hw, intervalIntegral.integral_add hu hv,
      modeX_integral_energyDensity 𝓕 hL (Ne.symm hS.1) (E m) (φ m) t hp, ih hS.2,
      modeX_sum_modeX_integral_interferenceEnergyDensity 𝓕 hL hS.2 E φ t hp (Ne.symm hS.1) hm,
      add_zero]

end Electromagnetism.PlaneParallelCavity
