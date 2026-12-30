/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.IsExtrema
/-!

# Superposition of solutions of Maxwell's equations

## i. Overview

Physlib's `ElectromagneticPotential.IsExtrema` says that a potential solves Maxwell's
equations, the equations of motion of the electromagnetic Lagrangian, for a given current
density. Maxwell's equations are linear. So the sum of two solutions is a solution, with the
sum of the two current densities. This is the superposition principle. Likewise a multiple of a
solution is a solution, with the same multiple of the current density. These facts let us build
new solutions from old ones, for example by adding the field of a source to the field of its
image in a mirror.

## ii. Key results

- `ElectromagneticPotential.IsExtrema.add` : the superposition principle.
- `ElectromagneticPotential.IsExtrema.smul` : a multiple of a solution is a solution.
- `ElectromagneticPotential.isExtrema_neg_iff` : minus a potential solves Maxwell's equations
  with minus the current density exactly when the potential solves them with the current
  density.

## iii. Table of contents

- A. The superposition principle
- B. Scaling a solution

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., Introduction, section I.3 (linear
  superposition). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open ContDiff

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The superposition principle

-/

/-- The superposition principle. If one potential solves Maxwell's equations with one current
density, and a second potential solves them with a second current density, then their sum
solves them with the sum of the current densities. -/
lemma IsExtrema.add {𝓕 : FreeSpace} {A B : ElectromagneticPotential d}
    {J K : LorentzCurrentDensity d} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hJ : ContDiff ℝ ∞ J) (hK : ContDiff ℝ ∞ K) (h₁ : IsExtrema 𝓕 A J)
    (h₂ : IsExtrema 𝓕 B K) : IsExtrema 𝓕 (A + B) (J + K) := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  have hB2 : ContDiff ℝ 2 B := hB.of_le ENat.LEInfty.out
  have hJK : ContDiff ℝ ∞ (J + K) := hJ.add hK
  rw [isExtrema_iff_toFieldStrength_eval _ hA _ hJ] at h₁
  rw [isExtrema_iff_toFieldStrength_eval _ hB _ hK] at h₂
  rw [isExtrema_iff_toFieldStrength_eval _ (hA.add hB) _ hJK]
  intro x ν
  simp only [toFieldStrength_eval_add _ _ _ (hA2.differentiable (by simp))
    (hB2.differentiable (by simp)), SpaceTime.deriv_eq]
  rw [Pi.add_apply, Lorentz.Vector.apply_add, mul_add, ← h₁ x ν, ← h₂ x ν,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [fderiv_fun_add (toFieldStrength_eval_differentiable hA2 _)
    (toFieldStrength_eval_differentiable hB2 _), _root_.add_apply, SpaceTime.deriv_eq,
    SpaceTime.deriv_eq]

/-!

## B. Scaling a solution

-/

/-- Maxwell's equations are linear. So if a potential solves them with a given current density,
then a real multiple of the potential solves them with the same multiple of the current
density. -/
lemma IsExtrema.smul {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {J : LorentzCurrentDensity d} (c : ℝ) (hA : ContDiff ℝ ∞ A) (hJ : ContDiff ℝ ∞ J)
    (h : IsExtrema 𝓕 A J) : IsExtrema 𝓕 (c • A) (c • J) := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  rw [isExtrema_iff_toFieldStrength_eval _ hA _ hJ] at h
  rw [isExtrema_iff_toFieldStrength_eval (c • A) (hA.const_smul c) (c • J) (hJ.const_smul c)]
  intro x ν
  simp only [toFieldStrength_eval_smul _ A _ (hA2.differentiable (by simp)), SpaceTime.deriv_eq,
    fderiv_const_mul (toFieldStrength_eval_differentiable hA2 _)] at h ⊢
  rw [Pi.smul_apply, Lorentz.Vector.apply_smul, mul_left_comm, ← h x ν, Finset.mul_sum]
  simp

/-- Reversing the sign of a potential and of its current density reverses the sign of the
electric and magnetic fields and of the charges. Minus the potential solves Maxwell's equations
with minus the current density exactly when the potential solves them with the current
density. -/
lemma isExtrema_neg_iff {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    {J : LorentzCurrentDensity d} (hA : ContDiff ℝ ∞ A) (hJ : ContDiff ℝ ∞ J) :
    IsExtrema 𝓕 (-A) (-J) ↔ IsExtrema 𝓕 A J := by
  have h₁ : (-1 : ℝ) • -A = A := by ext1; simp
  have h₂ : (-1 : ℝ) • A = -A := by ext1; simp
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simpa [h₁] using h.smul (-1) hA.neg (J := -J) hJ.neg
  · simpa [h₂] using h.smul (-1) hA hJ

/-- The zero potential solves the vacuum Maxwell equations. -/
lemma isExtrema_zero (𝓕 : FreeSpace) : IsExtrema 𝓕 (0 : ElectromagneticPotential d) 0 := by
  have hA : ContDiff ℝ ∞ (0 : ElectromagneticPotential d) := contDiff_zero_fun
  have hJ : ContDiff ℝ ∞ (0 : LorentzCurrentDensity d) := contDiff_zero_fun
  rw [isExtrema_iff_toFieldStrength_eval _ hA _ hJ]
  intro x ν
  simp only [SpaceTime.deriv_eq, toFieldStrength_eval_apply]
  simp

end ElectromagneticPotential

end Electromagnetism
