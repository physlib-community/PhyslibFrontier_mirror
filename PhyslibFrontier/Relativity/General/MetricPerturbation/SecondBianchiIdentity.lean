/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.LinearizedEinsteinTensor
/-!

# The second Bianchi identity in linearized gravity

## i. Overview

In linearized gravity the second Bianchi identity involves ordinary derivatives of curvature.
Contracting once relates the divergence of the Riemann tensor to derivatives of the Ricci
tensor. Contracting twice shows that the Einstein tensor has zero divergence, even before
imposing the field equation or choosing a gauge.

## ii. Key results

- `MetricPerturbation.linearizedRiemannTensor_second_bianchi` : the differential identity.
- `MetricPerturbation.linearizedRiemannTensor_contracted_bianchi` : the first contraction.
- `MetricPerturbation.deriv_linearizedScalarCurvature_eq` : the second contraction.
- `MetricPerturbation.linearizedEinsteinTensor_contracted_bianchi` : the vanishing divergence.

## iii. Table of contents

- A. The differential identity
- B. Contractions of the differential identity
- C. Divergence of the Einstein tensor

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 3, Curvature, discussion of the
  Bianchi identity and its contractions for the full curvature tensor.
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll3.html>. [ref: Carroll1997]
* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.5) for the linearized curvature.
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]

-/

@[expose] public section

open SpaceTime ContinuousLinearMap
open scoped minkowskiMatrix

namespace GeneralRelativity.MetricPerturbation

variable {d : ℕ} {h : MetricPerturbation d}

/-!

## A. The differential identity

-/

/-- The cyclic sum of derivatives of the linearized Riemann tensor over the derivative
index and the last index pair vanishes. -/
lemma linearizedRiemannTensor_second_bianchi (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (κ μ ν ρ σ : Fin 1 ⊕ Fin d) :
    ∂_ κ (fun y => h.linearizedRiemannTensor y μ ν ρ σ) x +
      ∂_ ρ (fun y => h.linearizedRiemannTensor y μ ν σ κ) x +
      ∂_ σ (fun y => h.linearizedRiemannTensor y μ ν κ ρ) x = 0 := by
  have flip (a b c i j : Fin 1 ⊕ Fin d) :
      ∂_ a (∂_ b (∂_ c (fun y => h y i j))) = ∂_ c (∂_ b (∂_ a (fun y => h y i j))) := by
    have hc := contDiff_component hh i j
    have ht : ContDiff ℝ 2 (fun y => h y i j) := hc.of_le (by norm_num)
    rw [deriv_commute a b _ (contDiff_deriv c _ hc), deriv_commute a c _ ht,
      deriv_commute b c _ (contDiff_deriv a _ hc)]
  simp only [deriv_linearizedRiemannTensor hh]
  rw [flip κ ν ρ μ σ, flip κ μ σ ν ρ, flip κ μ ρ ν σ, flip κ ν σ μ ρ,
    flip ρ ν σ μ κ, flip ρ μ σ ν κ]
  ring

/-!

## B. Contractions of the differential identity

-/

/-- The divergence of the linearized Riemann tensor is the antisymmetrized derivative
of the linearized Ricci tensor, with no factor of one half. -/
lemma linearizedRiemannTensor_contracted_bianchi (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (ν κ σ : Fin 1 ⊕ Fin d) :
    ∑ μ, η μ μ * ∂_ μ (fun y => h.linearizedRiemannTensor y μ ν κ σ) x =
      ∂_ κ (fun y => h.linearizedRicciTensor y ν σ) x -
      ∂_ σ (fun y => h.linearizedRicciTensor y ν κ) x := by
  rw [deriv_linearizedRicciTensor hh, deriv_linearizedRicciTensor hh,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← mul_sub]
  congr 1
  have hb := linearizedRiemannTensor_second_bianchi hh x μ μ ν κ σ
  have he : (fun y => h.linearizedRiemannTensor y μ ν σ μ) =
      -(fun y => h.linearizedRiemannTensor y μ ν μ σ) :=
    funext fun y => linearizedRiemannTensor_antisymm_right h y μ ν σ μ
  rw [he, SpaceTime.deriv_eq κ, fderiv_neg, neg_apply, ← SpaceTime.deriv_eq] at hb
  linarith only [hb]

/-- The gradient of the linearized scalar curvature is twice the divergence of the
linearized Ricci tensor. -/
lemma deriv_linearizedScalarCurvature_eq (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (κ : Fin 1 ⊕ Fin d) :
    ∂_ κ h.linearizedScalarCurvature x =
      2 * ∑ μ, η μ μ * ∂_ μ (fun y => h.linearizedRicciTensor y μ κ) x := by
  rw [deriv_linearizedScalarCurvature hh, two_mul]
  have he (μ : Fin 1 ⊕ Fin d) :
      ∂_ μ (fun y => h.linearizedRicciTensor y μ κ) x =
        ∑ ν, η ν ν * ∂_ μ (fun y => h.linearizedRiemannTensor y μ ν κ ν) x := by
    simp only [linearizedRicciTensor_eq_sum]
    exact congrFun (deriv_sum_const_mul μ Finset.univ (fun ν => η ν ν) fun ν _ =>
      differentiable_linearizedRiemannTensor hh μ ν κ ν) x
  conv_rhs =>
    lhs
    simp only [he, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ν _ => ?_
  simp_rw [mul_left_comm (η _ _) (η ν ν), ← Finset.mul_sum]
  rw [linearizedRiemannTensor_contracted_bianchi hh, ← mul_add, sub_add_cancel]

/-!

## C. Divergence of the Einstein tensor

-/

/-- The linearized Einstein tensor has vanishing divergence in every gauge. -/
lemma linearizedEinsteinTensor_contracted_bianchi (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (ν : Fin 1 ⊕ Fin d) :
    ∑ μ, η μ μ * ∂_ μ (fun y => h.linearizedEinsteinTensor y μ ν) x = 0 := by
  simp only [deriv_linearizedEinsteinTensor hh, mul_sub, Finset.sum_sub_distrib]
  rw [sub_eq_zero]
  symm
  rw [Finset.sum_eq_single ν]
  · rw [mul_assoc (1 / 2 : ℝ), mul_left_comm, ← mul_assoc (η ν ν),
      minkowskiMatrix.η_apply_mul_η_apply_diag, one_mul, deriv_linearizedScalarCurvature_eq hh]
    ring
  · intro μ _ hμ
    simp [minkowskiMatrix.off_diag_zero hμ]
  · simp

end GeneralRelativity.MetricPerturbation
