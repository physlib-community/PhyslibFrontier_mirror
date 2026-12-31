/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
public import PhyslibFrontier.QuantumMechanics.LandauSystem.LinearGaugeSpectrum
/-!

# Gauge independence of the Landau levels

## i. Overview

Two vector potentials of temperate growth on the plane that generate the same uniform
magnetic field differ by a gradient. The scalar gauge function can be chosen to have
temperate growth, so the corresponding phase preserves Schwartz wavefunctions. This gives
every Landau level in each such gauge without assuming a vacuum in that gauge.

## ii. Key results

- `nonempty_gaugeTransformation` relates any two gauges at fixed mass, charge and field.
- `hamiltonian_hasEigenvalue_iff_energyLevel` characterizes the Schwartz point spectrum.

## iii. Table of contents

- A. Difference of vector potentials
- B. Gauge equivalence and the Landau levels

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, section 1.4,
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Module.End

variable (S T : LandauSystem)

/-!

## A. Difference of vector potentials

-/

/-- The difference of the final and initial vector potentials as a one-form on the plane. -/
def potentialDifference (x : Space 2) : Space 2 →L[ℝ] ℝ :=
  (T.potential 0 x - S.potential 0 x) • Space.coordCLM 0 +
    (T.potential 1 x - S.potential 1 x) • Space.coordCLM 1

lemma potentialDifference_basis (i : Fin 2) (x : Space 2) :
    S.potentialDifference T x (Space.basis i) = T.potential i x - S.potential i x := by
  fin_cases i <;> simp [potentialDifference, Space.coordCLM_apply, Space.coord_apply,
    Space.basis_apply]

lemma potentialDifference_hasTemperateGrowth : (S.potentialDifference T).HasTemperateGrowth := by
  have h (i) := (T.growth i).sub (S.growth i)
  exact ((h 0).smul (Function.HasTemperateGrowth.const _)).add
    ((h 1).smul (Function.HasTemperateGrowth.const _))

lemma fderiv_potentialDifference_basis (x : Space 2) (i j : Fin 2) :
    fderiv ℝ (S.potentialDifference T) x (Space.basis i) (Space.basis j) =
      ∂[i] (T.potential j) x - ∂[i] (S.potential j) x := by
  have hd := (S.potentialDifference_hasTemperateGrowth T).1.differentiable (by simp) x
  have h := (hd.hasFDerivAt.clm_apply (hasFDerivAt_const (𝕜 := ℝ) (Space.basis j) x))
  simp only [potentialDifference_basis, ContinuousLinearMap.comp_zero, zero_add] at h
  have ht := (T.growth j).1.differentiable (by simp) x
  have hs := (S.growth j).1.differentiable (by simp) x
  exact DFunLike.congr_fun (h.unique (ht.hasFDerivAt.sub hs.hasFDerivAt)) (Space.basis i)

/-- At equal magnetic field the difference of the vector potentials is a closed one-form. -/
lemma fderiv_potentialDifference_symmetric (hB : S.field = T.field) (x u v : Space 2) :
    fderiv ℝ (S.potentialDifference T) x u v = fderiv ℝ (S.potentialDifference T) x v u := by
  have hb (i j : Fin 2) : fderiv ℝ (S.potentialDifference T) x (Space.basis i) (Space.basis j) =
      fderiv ℝ (S.potentialDifference T) x (Space.basis j) (Space.basis i) := by
    rw [fderiv_potentialDifference_basis, fderiv_potentialDifference_basis]
    fin_cases i <;> fin_cases j <;> simp <;> linarith [S.curl x, T.curl x]
  rw [← Space.basis.sum_repr u, ← Space.basis.sum_repr v]
  simp [Fin.sum_univ_two, hb 1 0]
  ring

/-!

## B. Gauge equivalence and the Landau levels

-/

/-- Two vector potentials of temperate growth on the plane that generate the same uniform
magnetic field differ by the gradient of a gauge function of temperate growth. -/
lemma exists_gauge_of_field_eq (hB : S.field = T.field) :
    ∃ g : Space 2 → ℝ, g.HasTemperateGrowth ∧ ∀ i x,
      ∂[i] g x = T.potential i x - S.potential i x := by
  have hg := S.potentialDifference_hasTemperateGrowth T
  obtain ⟨f, hf⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hg.1.differentiable (by simp)).differentiableOn
    (fun x _ => S.fderiv_potentialDifference_symmetric T hB x)
  let g := fun x => f x - f 0
  have hd (x) : HasFDerivAt g (S.potentialDifference T x) x :=
    (hf x (Set.mem_univ x)).sub_const _
  have he : fderiv ℝ g = S.potentialDifference T := funext fun x => (hd x).fderiv
  refine ⟨g, ?_, fun i x => ?_⟩
  · obtain ⟨k, C, hC, h⟩ := hg.norm_iteratedFDeriv_le_uniform 0
    refine Function.HasTemperateGrowth.of_fderiv (he.symm ▸ hg)
      (fun x => (hd x).differentiableAt) (k := k + 1) (C := C) fun x => ?_
    have bound (y) (hy : y ∈ Metric.closedBall (0 : Space 2) ‖x‖) :
        ‖fderiv ℝ f y‖ ≤ C * (1 + ‖x‖) ^ k := by
      rw [(hf y (Set.mem_univ y)).fderiv]
      have hy' : ‖y‖ ≤ ‖x‖ := by simpa using hy
      calc
        _ ≤ C * (1 + ‖y‖) ^ k := by simpa using h 0 le_rfl y
        _ ≤ _ := by gcongr
    have hm := (convex_closedBall (0 : Space 2) ‖x‖).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ => (hf y (Set.mem_univ y)).differentiableAt) bound
      (Metric.mem_closedBall_self (norm_nonneg x)) (show x ∈ Metric.closedBall 0 ‖x‖ by simp)
    rw [sub_zero] at hm
    rw [pow_succ, ← mul_assoc]
    exact hm.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity))
  · rw [Space.deriv_eq, he, potentialDifference_basis]

/-- Any two gauges of the same Landau system are related by a gauge transformation. -/
lemma nonempty_gaugeTransformation (hm : S.mass = T.mass) (hq : S.charge = T.charge)
    (hB : S.field = T.field) : Nonempty (GaugeTransformation S T) := by
  obtain ⟨g, hg, hd⟩ := S.exists_gauge_of_field_eq T hB
  exact ⟨⟨hm, hq, hB, g, hg, hd⟩⟩

/-- When the product of charge and magnetic field is positive, the Hamiltonian on Schwartz
wavefunctions has exactly the Landau levels as eigenvalues for every vector potential of
temperate growth generating that uniform field. -/
lemma hamiltonian_hasEigenvalue_iff_energyLevel (h : 0 < S.charge * S.field) (E : ℂ) :
    HasEigenvalue S.hamiltonian.toLinearMap E ↔ ∃ n : ℕ, E = S.energyLevel n := by
  let R := linearGauge S.mass S.charge S.field (1 / 2) S.mass_pos
  obtain ⟨G⟩ := R.nonempty_gaugeTransformation S rfl rfl rfl
  rw [G.hamiltonian_hasEigenvalue_iff]
  exact hamiltonian_hasEigenvalue_iff_linearGauge_one_half S.mass S.charge S.field S.mass_pos h E

end QuantumMechanics.LandauSystem
