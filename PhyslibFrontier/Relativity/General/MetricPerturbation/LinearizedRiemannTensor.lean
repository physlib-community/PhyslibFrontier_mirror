/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.GaugeTransformation
/-!

# The linearized Riemann tensor

## i. Overview

The Riemann tensor describes the curvature of spacetime, which is felt as tidal forces. For the
metric `g_μν = η_μν + h_μν` its part of first order in the perturbation is
`R_μνρσ = ½ (∂_ν ∂_ρ h_μσ + ∂_μ ∂_σ h_νρ - ∂_μ ∂_ρ h_νσ - ∂_ν ∂_σ h_μρ)`. We take this formula as
the definition of the linearized Riemann tensor. It has the same form in both signatures of the
metric, because `h_μν` and `R_μνρσ` change sign together.

The linearized Riemann tensor has the same symmetries in its indices as the full Riemann tensor. It
is also invariant under gauge transformations. So it is an observable of the weak gravitational
field, as the field strength is in electromagnetism.

## ii. Key results

- `MetricPerturbation.linearizedRiemannTensor` : the linearized Riemann tensor.
- `MetricPerturbation.linearizedRiemannTensor_pair_symm` : the symmetry `R_μνρσ = R_ρσμν`.
- `MetricPerturbation.linearizedRiemannTensor_bianchi` : the first Bianchi identity.
- `MetricPerturbation.linearizedRiemannTensor_gaugeTransform` : the linearized Riemann tensor is
  gauge invariant.
- `MetricPerturbation.linearizedRiemannTensor_gaugeTransform_zero` : a pure gauge perturbation has
  no curvature.

## iii. Table of contents

- A. The linearized Riemann tensor
- B. Symmetries in the indices
- C. Gauge invariance
- D. Spacetime derivatives

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.5) for the linearized Riemann tensor and equation (6.14) for its gauge
  invariance. <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>.
  [ref: Carroll1997]
* Carroll, Lecture Notes on General Relativity, chapter 3, Curvature, equations (3.64), (3.78) and
  (3.79) for the symmetries of the full Riemann tensor in its indices, and equation (3.80) for its
  first Bianchi identity. <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll3.html>.
  [ref: Carroll1997]
* Wikipedia, Riemann curvature tensor, section Symmetries and identities (for the name "first
  Bianchi identity").
  <https://en.wikipedia.org/wiki/Riemann_curvature_tensor#Symmetries_and_identities>.
  [ref: wikipedia_riemann_curvature_tensor]
* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, New J. Phys. 7 (2005)
  204, Section 2, equation (2.3) (the linearized Riemann tensor),
  <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S2>, and Section 2.1, near equation (2.21) (its
  gauge invariance), <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S2.SS1>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime

namespace GeneralRelativity

namespace MetricPerturbation

variable {d : ℕ}

/-!

## A. The linearized Riemann tensor

-/

/-- The linearized Riemann tensor
`R_μνρσ = ½ (∂_ν ∂_ρ h_μσ + ∂_μ ∂_σ h_νρ - ∂_μ ∂_ρ h_νσ - ∂_ν ∂_σ h_μρ)` of a metric perturbation
`h` at an event `x`. It is the curvature of spacetime to first order in the perturbation. This is
equation (6.5) of Carroll. -/
noncomputable def linearizedRiemannTensor (h : MetricPerturbation d) (x : SpaceTime d)
    (μ ν ρ σ : Fin 1 ⊕ Fin d) : ℝ :=
  1 / 2 * (∂_ ν (∂_ ρ (fun y => h y μ σ)) x + ∂_ μ (∂_ σ (fun y => h y ν ρ)) x
    - ∂_ μ (∂_ ρ (fun y => h y ν σ)) x - ∂_ ν (∂_ σ (fun y => h y μ ρ)) x)

/-- Minkowski space has no curvature. -/
@[simp]
lemma linearizedRiemannTensor_zero (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    (0 : MetricPerturbation d).linearizedRiemannTensor x μ ν ρ σ = 0 := by
  simp [linearizedRiemannTensor]

/-- The linearized Riemann tensor of the superposition of two weak gravitational fields is the sum
of their linearized Riemann tensors. -/
lemma linearizedRiemannTensor_add {h k : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (hk : ContDiff ℝ 2 k.val) (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    (h + k).linearizedRiemannTensor x μ ν ρ σ =
      h.linearizedRiemannTensor x μ ν ρ σ + k.linearizedRiemannTensor x μ ν ρ σ := by
  simp only [linearizedRiemannTensor, deriv_deriv_add hh hk]
  ring

/-!

## B. Symmetries in the indices

-/

/-- The linearized Riemann tensor is antisymmetric in its first two indices, as the full Riemann
tensor is by equation (3.78) of Carroll. -/
lemma linearizedRiemannTensor_antisymm_left (h : MetricPerturbation d) (x : SpaceTime d)
    (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    h.linearizedRiemannTensor x μ ν ρ σ = -h.linearizedRiemannTensor x ν μ ρ σ := by
  simp only [linearizedRiemannTensor]
  ring

/-- The linearized Riemann tensor is antisymmetric in its last two indices, as the full Riemann
tensor is by equation (3.64) of Carroll. -/
lemma linearizedRiemannTensor_antisymm_right (h : MetricPerturbation d) (x : SpaceTime d)
    (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    h.linearizedRiemannTensor x μ ν ρ σ = -h.linearizedRiemannTensor x μ ν σ ρ := by
  simp only [linearizedRiemannTensor]
  ring

/-- The linearized Riemann tensor of a twice continuously differentiable metric perturbation does
not change when its first and last pairs of indices are exchanged. Equation (3.79) of Carroll is
this symmetry of the full Riemann tensor. -/
lemma linearizedRiemannTensor_pair_symm {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    h.linearizedRiemannTensor x μ ν ρ σ = h.linearizedRiemannTensor x ρ σ μ ν := by
  simp only [linearizedRiemannTensor, h.symm _ ρ, h.symm _ σ]
  rw [deriv_commute σ μ _ (contDiff_component hh ν ρ), deriv_commute ρ ν _
    (contDiff_component hh μ σ), deriv_commute ρ μ _ (contDiff_component hh ν σ),
    deriv_commute σ ν _ (contDiff_component hh μ ρ)]
  ring

/-- The first Bianchi identity `R_μνρσ + R_μρσν + R_μσνρ = 0` of the linearized Riemann tensor of a
twice continuously differentiable metric perturbation. Equation (3.80) of Carroll is this identity
for the full Riemann tensor. -/
lemma linearizedRiemannTensor_bianchi {h : MetricPerturbation d} (hh : ContDiff ℝ 2 h.val)
    (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    h.linearizedRiemannTensor x μ ν ρ σ + h.linearizedRiemannTensor x μ ρ σ ν
      + h.linearizedRiemannTensor x μ σ ν ρ = 0 := by
  simp only [linearizedRiemannTensor, h.symm _ ρ ν, h.symm _ σ ν, h.symm _ σ ρ]
  rw [deriv_commute ρ ν _ (contDiff_component hh μ σ),
    deriv_commute σ ν _ (contDiff_component hh μ ρ),
    deriv_commute σ ρ _ (contDiff_component hh μ ν)]
  ring

/-!

## C. Gauge invariance

-/

/-- The linearized Riemann tensor is invariant under the gauge transformation
`h_μν ↦ h_μν + ∂_μ ξ_ν + ∂_ν ξ_μ` of the metric perturbation. This is equation (6.14) of
Carroll. -/
lemma linearizedRiemannTensor_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    (gaugeTransform ξ h).linearizedRiemannTensor x μ ν ρ σ =
      h.linearizedRiemannTensor x μ ν ρ σ := by
  have hd (α β : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (∂_ α (fun y => ξ y β)) :=
    contDiff_deriv α _ (hξ β)
  have hξ' (α : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (fun y => ξ y α) := (hξ α).of_le (by norm_num)
  simp only [linearizedRiemannTensor, deriv_deriv_gaugeTransform hξ hh]
  rw [deriv_commute ρ μ _ (hξ' σ), deriv_commute ν μ _ (hd ρ σ), deriv_commute ν ρ _ (hξ' σ),
    deriv_commute σ ρ _ (hξ' ν), deriv_commute σ ρ _ (hξ' μ), deriv_commute σ ν _ (hξ' ρ),
    deriv_commute σ μ _ (hξ' ρ), deriv_commute ν μ _ (hd σ ρ)]
  ring

/-- A pure gauge perturbation `∂_μ ξ_ν + ∂_ν ξ_μ` has no curvature, since it describes Minkowski
space in other coordinates. -/
lemma linearizedRiemannTensor_gaugeTransform_zero {ξ : SpaceTime d → Lorentz.CoVector d}
    (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ)) (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    (gaugeTransform ξ 0).linearizedRiemannTensor x μ ν ρ σ = 0 := by
  rw [linearizedRiemannTensor_gaugeTransform hξ contDiff_const, linearizedRiemannTensor_zero]

/-!

## D. Spacetime derivatives

-/

variable {h : MetricPerturbation d}

private lemma differentiable_deriv_deriv_component (hh : ContDiff ℝ 3 h.val)
    (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    Differentiable ℝ (∂_ μ (∂_ ν (fun y => h y ρ σ))) :=
  differentiable_deriv μ _ (contDiff_deriv ν _ (contDiff_component hh ρ σ))

lemma differentiable_linearizedRiemannTensor (hh : ContDiff ℝ 3 h.val)
    (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    Differentiable ℝ (fun y => h.linearizedRiemannTensor y μ ν ρ σ) := by
  have hd := differentiable_deriv_deriv_component hh
  exact ((((hd ν ρ μ σ).fun_add (hd μ σ ν ρ)).fun_sub
    (hd μ ρ ν σ)).fun_sub (hd ν σ μ ρ)).const_mul _

lemma deriv_linearizedRiemannTensor (hh : ContDiff ℝ 3 h.val) (x : SpaceTime d)
    (κ μ ν ρ σ : Fin 1 ⊕ Fin d) :
    ∂_ κ (fun y => h.linearizedRiemannTensor y μ ν ρ σ) x =
      1 / 2 * (∂_ κ (∂_ ν (∂_ ρ (fun y => h y μ σ))) x +
        ∂_ κ (∂_ μ (∂_ σ (fun y => h y ν ρ))) x -
        ∂_ κ (∂_ μ (∂_ ρ (fun y => h y ν σ))) x -
        ∂_ κ (∂_ ν (∂_ σ (fun y => h y μ ρ))) x) := by
  have hd := differentiable_deriv_deriv_component hh
  have ha := (hd ν ρ μ σ).fun_add (hd μ σ ν ρ)
  have hb := ha.fun_sub (hd μ ρ ν σ)
  simp only [linearizedRiemannTensor]
  rw [deriv_const_mul κ _ (hb.fun_sub (hd ν σ μ ρ))]
  dsimp only
  rw [SpaceTime.deriv_eq κ, fderiv_fun_sub (hb x) (hd ν σ μ ρ x),
    fderiv_fun_sub (ha x) (hd μ ρ ν σ x),
    fderiv_fun_add (hd ν ρ μ σ x) (hd μ σ ν ρ x)]
  rfl

end MetricPerturbation

end GeneralRelativity
