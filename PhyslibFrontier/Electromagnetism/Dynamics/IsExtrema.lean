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
sum of the two current densities. This is the superposition principle. In vacuum, with no
current, minus a solution is also a solution. These facts let us build new solutions from old
ones, for example by adding the field of a source to the field of its image in a mirror.

## ii. Key results

- `ElectromagneticPotential.IsExtrema.add` : the superposition principle.
- `ElectromagneticPotential.isExtrema_neg_iff` : in vacuum, minus a potential solves Maxwell's
  equations exactly when the potential does.

## iii. Table of contents

- A. The superposition principle
- B. Reversing the sign of a solution in vacuum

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

## B. Reversing the sign of a solution in vacuum

-/

/-- In vacuum, with no current, reversing the sign of a potential reverses the sign of its
electric and magnetic fields. Minus the potential solves Maxwell's equations exactly when the
potential does. -/
lemma isExtrema_neg_iff {𝓕 : FreeSpace} {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ ∞ A) : IsExtrema 𝓕 (-A) 0 ↔ IsExtrema 𝓕 A 0 := by
  have hneg : -A = (-1 : ℝ) • A := by ext1; simp
  have hA' : ContDiff ℝ ∞ (-A) := hA.neg
  have hJ : ContDiff ℝ ∞ (0 : LorentzCurrentDensity d) := contDiff_zero_fun
  rw [isExtrema_iff_toFieldStrength_eval _ hA' _ hJ, isExtrema_iff_toFieldStrength_eval _ hA _ hJ,
    hneg]
  simp only [toFieldStrength_eval_smul _ A _ (hA.differentiable (by simp)), neg_one_mul,
    SpaceTime.deriv_eq, fderiv_fun_neg, _root_.neg_apply, Finset.sum_neg_distrib,
    Pi.zero_apply, Lorentz.Vector.zero_apply, mul_zero, neg_eq_zero]

end ElectromagneticPotential

end Electromagnetism
