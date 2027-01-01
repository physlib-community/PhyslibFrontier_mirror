/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.LinearizedRiemannTensor
public import PhyslibFrontier.Relativity.General.MetricPerturbation.Trace
/-!

# The linearized Ricci tensor

## i. Overview

The Ricci tensor is the part of the curvature of spacetime that is determined by the matter at the
same event. In empty space it vanishes. To first order in the metric perturbation it is the
contraction `R_νσ = η^μρ R_μνρσ` of the linearized Riemann tensor. The Minkowski metric is diagonal,
so only the terms with `μ = ρ` contribute.

In terms of the perturbation it is
`R_νσ = ½ (∂_ν ∂^μ h_μσ + ∂_σ ∂^μ h_μν - ∂_ν ∂_σ h.trace - □h_νσ)`.

## ii. Key results

- `MetricPerturbation.linearizedRicciTensor` : the linearized Ricci tensor.
- `MetricPerturbation.linearizedRicciTensor_symm` : the linearized Ricci tensor is symmetric.
- `MetricPerturbation.linearizedRicciTensor_eq` : the linearized Ricci tensor in terms of the
  metric perturbation.
- `MetricPerturbation.linearizedRicciTensor_gaugeTransform` : the linearized Ricci tensor is gauge
  invariant.

## iii. Table of contents

- A. The linearized Ricci tensor
- B. The linearized Ricci tensor in terms of the perturbation
- C. Gauge invariance
- D. Spacetime derivatives
- E. Time-independent perturbations

## iv. References

* A. Einstein, Näherungsweise Integration der Feldgleichungen der Gravitation, Sitzungsber. Preuss.
  Akad. Wiss. (1916), pp. 688–696, cited as a whole (the linearized gravitational field equations
  and gravitational radiation in general relativity).
  <https://archive.org/details/sitzungsberichte1916deutsch/page/688>. [ref: einstein_1916]
* A. Einstein, Über Gravitationswellen, Sitzungsber. Preuss. Akad. Wiss. (1918), pp. 154–167, cited
  as a whole (linearized gravitational field equations and the energy carried by gravitational
  waves). <https://archive.org/details/mobot31753002089727/page/154>. [ref: einstein_1918]
* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.6).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]
* Wikipedia, Linearized gravity, section Weak-field approximation.
  <https://en.wikipedia.org/wiki/Linearized_gravity#Weak-field_approximation>.
  [ref: wikipedia_linearized_gravity]

-/

@[expose] public section

open SpaceTime

open scoped minkowskiMatrix

namespace GeneralRelativity

namespace MetricPerturbation

variable {d : ℕ}

/-!

## A. The linearized Ricci tensor

-/

/-- The linearized Ricci tensor `R_νσ = η^μρ R_μνρσ` of a metric perturbation at an event. It is the
contraction of the first and third indices of the linearized Riemann tensor. -/
noncomputable def linearizedRicciTensor (h : MetricPerturbation d) (x : SpaceTime d)
    (ν σ : Fin 1 ⊕ Fin d) : ℝ :=
  ∑ μ, η μ μ * h.linearizedRiemannTensor x μ ν μ σ

/-- The Ricci tensor of Minkowski space vanishes. -/
@[simp]
lemma linearizedRicciTensor_zero (x : SpaceTime d) (ν σ : Fin 1 ⊕ Fin d) :
    (0 : MetricPerturbation d).linearizedRicciTensor x ν σ = 0 := by
  simp [linearizedRicciTensor]

/-- The linearized Ricci tensor of the superposition of two weak gravitational fields is the sum of
their linearized Ricci tensors. -/
lemma linearizedRicciTensor_add {h k : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (hk : ContDiff ℝ 2 k.val) (x : SpaceTime d) (ν σ : Fin 1 ⊕ Fin d) :
    (h + k).linearizedRicciTensor x ν σ =
      h.linearizedRicciTensor x ν σ + k.linearizedRicciTensor x ν σ := by
  simp only [linearizedRicciTensor, linearizedRiemannTensor_add hh hk, mul_add,
    Finset.sum_add_distrib]

/-- The linearized Ricci tensor of a twice continuously differentiable metric perturbation is
symmetric. -/
lemma linearizedRicciTensor_symm {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) (ν σ : Fin 1 ⊕ Fin d) :
    h.linearizedRicciTensor x ν σ = h.linearizedRicciTensor x σ ν :=
  Finset.sum_congr rfl fun μ _ => by rw [linearizedRiemannTensor_pair_symm hh]

/-!

## B. The linearized Ricci tensor in terms of the perturbation

-/

/-- The linearized Ricci tensor is
`½ (∂_ν ∂^μ h_μσ + ∂_σ ∂^μ h_μν - ∂_ν ∂_σ h.trace - □h_νσ)` for a twice continuously differentiable
metric perturbation `h`. This is equation (6.6) of Carroll. -/
lemma linearizedRicciTensor_eq {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) (ν σ : Fin 1 ⊕ Fin d) :
    h.linearizedRicciTensor x ν σ =
      1 / 2 * (∑ μ, η μ μ * ∂_ ν (∂_ μ (fun y => h y μ σ)) x
        + ∑ μ, η μ μ * ∂_ σ (∂_ μ (fun y => h y μ ν)) x
        - ∂_ ν (∂_ σ h.trace) x - dAlembertian (fun y => h y ν σ) x) := by
  simp only [linearizedRicciTensor, linearizedRiemannTensor, deriv_deriv_trace hh,
    dAlembertian_apply, smul_eq_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [deriv_commute μ σ _ (contDiff_component hh ν μ)]
  simp only [h.symm _ ν μ]
  ring

/-!

## C. Gauge invariance

-/

/-- The linearized Ricci tensor is invariant under gauge transformations of the metric
perturbation. -/
lemma linearizedRicciTensor_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) (ν σ : Fin 1 ⊕ Fin d) :
    (gaugeTransform ξ h).linearizedRicciTensor x ν σ = h.linearizedRicciTensor x ν σ := by
  simp only [linearizedRicciTensor, linearizedRiemannTensor_gaugeTransform hξ hh]

/-!

## D. Spacetime derivatives

-/

variable {h : MetricPerturbation d}

/-- Contracting the second and fourth indices of the linearized Riemann tensor
also gives the linearized Ricci tensor. -/
lemma linearizedRicciTensor_eq_sum (h : MetricPerturbation d) (x : SpaceTime d)
    (μ κ : Fin 1 ⊕ Fin d) :
    h.linearizedRicciTensor x μ κ = ∑ ν, η ν ν * h.linearizedRiemannTensor x μ ν κ ν := by
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [linearizedRiemannTensor_antisymm_left h x ν μ ν κ,
    linearizedRiemannTensor_antisymm_right h x μ ν ν κ, neg_neg]

lemma differentiable_linearizedRicciTensor (hh : ContDiff ℝ 3 h.val)
    (ν σ : Fin 1 ⊕ Fin d) : Differentiable ℝ (fun y => h.linearizedRicciTensor y ν σ) :=
  Differentiable.fun_sum fun μ _ =>
    (differentiable_linearizedRiemannTensor hh μ ν μ σ).const_mul _

lemma deriv_linearizedRicciTensor (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (κ ν σ : Fin 1 ⊕ Fin d) :
    ∂_ κ (fun y => h.linearizedRicciTensor y ν σ) x =
      ∑ μ, η μ μ * ∂_ κ (fun y => h.linearizedRiemannTensor y μ ν μ σ) x :=
  congrFun (deriv_sum_const_mul κ Finset.univ (fun μ => η μ μ) fun μ _ =>
    differentiable_linearizedRiemannTensor hh μ ν μ σ) x

/-!

## E. Time-independent perturbations

-/

/-- The time-time component of the linearized Ricci tensor of a time-independent metric
perturbation is minus half the wave operator applied to the time-time component of the
perturbation. -/
lemma linearizedRicciTensor_time_time_of_deriv_time_eq_zero (hh : ContDiff ℝ 2 h.val)
    (hs : ∀ μ ν, ∂_ (Sum.inl 0) (fun y => h y μ ν) = 0) (x : SpaceTime d) :
    h.linearizedRicciTensor x (Sum.inl 0) (Sum.inl 0) =
      -(1 / 2) * dAlembertian (fun y => h y (Sum.inl 0) (Sum.inl 0)) x := by
  simp only [linearizedRicciTensor, linearizedRiemannTensor_time_of_deriv_time_eq_zero hh hs,
    dAlembertian_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => by ring

end MetricPerturbation

end GeneralRelativity
