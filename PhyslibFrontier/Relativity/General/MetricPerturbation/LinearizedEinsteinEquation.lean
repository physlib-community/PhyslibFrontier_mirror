/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.SecondBianchiIdentity
public import PhyslibFrontier.Relativity.General.StressEnergyTensorField.StaticDust
/-!

# The linearized Einstein equation

## i. Overview

The linearized Einstein tensor couples to the stress-energy field independently of the
choice of gauge. We use units in which the speed of light is one. With the speed of light `c`
restored, the time coordinate of spacetime is `c t` and the coupling `G` is replaced by `G / c⁴`.

## ii. Key results

- `MetricPerturbation.LinearizedEinsteinEquation` : the linearized Einstein equation.
- `MetricPerturbation.LinearizedEinsteinEquation.stress_energy_conservation` : source conservation.
- `MetricPerturbation.laplacian_eq_of_linearizedEinsteinEquation_staticDust` : Poisson's equation
  for time-independent solutions with pressureless matter at rest.

## iii. Table of contents

- A. The linearized Einstein equation
- B. Constraints on the source
- C. Time-independent solutions

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2,
  field equation between (2.61) and (2.62).
  <https://arxiv.org/pdf/gr-qc/0501041#page=11>.
  [ref: flanagan_hughes_2005]
* Carroll, Lecture Notes on General Relativity, chapter 4, Gravitation, equation (4.35),
  Poisson's equation for the Newtonian potential.
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll4.html>. [ref: Carroll1997]

-/

@[expose] public section

open SpaceTime Space Sum
open scoped minkowskiMatrix

namespace GeneralRelativity.MetricPerturbation

variable {d : ℕ}

/-!

## A. The linearized Einstein equation

-/

/-- The linearized Einstein tensor equals `8π G` times the stress-energy source `T`, with
coupling `G`. In units where the speed of light is one the coupling is Newton's constant, and
for speed of light `c` it is Newton's constant divided by `c⁴`. -/
def LinearizedEinsteinEquation (h : MetricPerturbation d) (G : ℝ)
    (T : StressEnergyTensorField d) : Prop :=
  ∀ x μ ν, h.linearizedEinsteinTensor x μ ν = 8 * Real.pi * G * T.val x μ ν

lemma linearizedEinsteinEquation_iff (h : MetricPerturbation d) (G : ℝ)
    (T : StressEnergyTensorField d) :
    h.LinearizedEinsteinEquation G T ↔
      ∀ x μ ν, h.linearizedEinsteinTensor x μ ν = 8 * Real.pi * G * T.val x μ ν := Iff.rfl

/-- A gauge transformation preserves the linearized Einstein equation with the same source. -/
lemma linearizedEinsteinEquation_gaugeTransform_iff {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (G : ℝ) (T : StressEnergyTensorField d) :
    (gaugeTransform ξ h).LinearizedEinsteinEquation G T ↔ h.LinearizedEinsteinEquation G T := by
  simp only [linearizedEinsteinEquation_iff, linearizedEinsteinTensor_gaugeTransform hξ hh]

/-!

## B. Constraints on the source

-/

variable {h : MetricPerturbation d} {G : ℝ} {T : StressEnergyTensorField d}

/-- For nonzero Newton's constant the linearized Einstein tensor determines the source. -/
lemma LinearizedEinsteinEquation.val_eq (he : h.LinearizedEinsteinEquation G T)
    (hG : G ≠ 0) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    T.val x μ ν = (8 * Real.pi * G)⁻¹ * h.linearizedEinsteinTensor x μ ν := by
  rw [he x μ ν, inv_mul_cancel_left₀ (by exact mul_ne_zero (by positivity) hG)]

/-- The stress-energy source of a solution to the linearized Einstein equation is symmetric
for nonzero Newton's constant. -/
lemma LinearizedEinsteinEquation.val_symm (he : h.LinearizedEinsteinEquation G T)
    (hG : G ≠ 0) (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    T.val x μ ν = T.val x ν μ := by
  rw [he.val_eq hG x μ ν, he.val_eq hG x ν μ, linearizedEinsteinTensor_symm hh]

lemma LinearizedEinsteinEquation.differentiable_val (he : h.LinearizedEinsteinEquation G T)
    (hG : G ≠ 0) (hh : ContDiff ℝ 3 h.val) (μ ν : Fin 1 ⊕ Fin d) :
    Differentiable ℝ (fun y => T.val y μ ν) := by
  simp only [he.val_eq hG]
  exact (differentiable_linearizedEinsteinTensor hh μ ν).const_mul _

/-- For nonzero Newton's constant the linearized Einstein equation implies local
conservation of stress-energy. -/
lemma LinearizedEinsteinEquation.stress_energy_conservation (he : h.LinearizedEinsteinEquation G T)
    (hG : G ≠ 0) (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d) (ν : Fin 1 ⊕ Fin d) :
    ∑ μ, η μ μ * ∂_ μ (fun y => T.val y μ ν) x = 0 := by
  simp only [he.val_eq hG, deriv_const_mul _ _ (differentiable_linearizedEinsteinTensor hh _ _)]
  simp_rw [mul_left_comm (η _ _) (8 * Real.pi * G)⁻¹, ← Finset.mul_sum]
  rw [linearizedEinsteinTensor_contracted_bianchi hh, mul_zero]

/-!

## C. Time-independent solutions

-/

/-- For any time-independent solution of the linearized Einstein equation for pressureless matter
at rest, the potential `Φ` defined by its time-time component `2Φ/c²`, with `c` the speed of light,
solves Poisson's equation. -/
lemma laplacian_eq_of_linearizedEinsteinEquation_staticDust {c : SpeedOfLight}
    {h : MetricPerturbation 3} {Φ : Space → ℝ} (hh : ContDiff ℝ 2 h.val)
    (hs : ∀ μ ν, ∂_ (inl 0) (fun y => h y μ ν) = 0)
    (hΦ : ContDiff ℝ 2 Φ) (h00 : ∀ x, h x (inl 0) (inl 0) = 2 / c.val ^ 2 * Φ x.space)
    {G : ℝ} {ρ : Space → ℝ}
    (he : h.LinearizedEinsteinEquation (G / c.val ^ 4) (StressEnergyTensorField.staticDust c ρ))
    (y : Space) : Δ Φ y = 4 * Real.pi * G * ρ y := by
  have hc : c.val ≠ 0 := c.pos.ne'
  let x : SpaceTime 3 := (toTimeAndSpace 1).symm (0, y)
  have hx : x.space = y := space_toTimeAndSpace_symm _ _
  have hR := h.linearizedRicciTensor_eq_linearizedEinsteinTensor_sub (by decide : (3 : ℕ) ≠ 1)
    x (inl 0) (inl 0)
  rw [linearizedRicciTensor_time_time_of_deriv_time_eq_zero hh hs] at hR
  simp only [h00] at hR
  rw [dAlembertian_const_mul_comp_space _ hΦ] at hR
  simp only [he x, StressEnergyTensorField.staticDust_val, Fintype.sum_sum_type,
    Fin.sum_univ_one, and_self, reduceCtorEq, ite_true, ite_false, mul_zero,
    Finset.sum_const_zero, add_zero, minkowskiMatrix.inl_0_inl_0, hx] at hR
  field_simp at hR
  norm_num at hR
  linear_combination hR / 2

end GeneralRelativity.MetricPerturbation
