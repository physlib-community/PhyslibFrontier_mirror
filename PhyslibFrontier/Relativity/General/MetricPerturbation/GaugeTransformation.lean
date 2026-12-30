/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.CoVector.Basic
public import PhyslibFrontier.Relativity.General.MetricPerturbation.Basic
/-!

# Gauge transformations of metric perturbations

## i. Overview

The split `g_μν = η_μν + h_μν` of a metric depends on the coordinates. A small change of the
coordinates along a vector field `ξ` keeps the metric close to the Minkowski metric. To first order
it changes the perturbation by `h_μν ↦ h_μν + ∂_μ ξ_ν + ∂_ν ξ_μ`. This is the gauge transformation
of linearized gravity. Perturbations related by it describe the same gravitational field.

The gauge transformation of the zero perturbation is `∂_μ ξ_ν + ∂_ν ξ_μ`. Such a perturbation is
called pure gauge. It describes Minkowski space in slightly changed coordinates.

## ii. Key results

- `MetricPerturbation.gaugeTransform` : the gauge transformation
  `h_μν ↦ h_μν + ∂_μ ξ_ν + ∂_ν ξ_μ`.
- `MetricPerturbation.gaugeTransform_gaugeTransform` : two gauge transformations in a row are the
  gauge transformation by the sum of the gauge parameters.
- `MetricPerturbation.deriv_deriv_gaugeTransform` : the second derivatives of a gauge transformed
  perturbation.

## iii. Table of contents

- A. Gauge transformations
- B. Derivatives of a gauge transformed perturbation

## iv. References

* Carroll, Lecture Notes on General Relativity, chapter 6, Weak Fields and Gravitational
  Radiation, equation (6.13).
  <https://ned.ipac.caltech.edu/level5/March01/Carroll3/Carroll6.html>. [ref: Carroll1997]
* Wikipedia, Linearized gravity, section Gauge invariance.
  <https://en.wikipedia.org/wiki/Linearized_gravity#Gauge_invariance>.
  [ref: wikipedia_linearized_gravity]
* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, New J. Phys. 7 (2005)
  204, Section 2, equation (2.8) (the gauge transformation as a change of coordinates, with the
  opposite sign of `ξ`). <https://ar5iv.labs.arxiv.org/html/gr-qc/0501041#S2>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime

namespace GeneralRelativity

namespace MetricPerturbation

variable {d : ℕ}

/-!

## A. Gauge transformations

-/

/-- The gauge transformation `h_μν ↦ h_μν + ∂_μ ξ_ν + ∂_ν ξ_μ` of a metric perturbation, with gauge
parameter the covector field `ξ`. It is the effect on the perturbation, to first order, of a small
change of the coordinates along `ξ`. This is equation (6.13) of Carroll. -/
noncomputable def gaugeTransform (ξ : SpaceTime d → Lorentz.CoVector d)
    (h : MetricPerturbation d) : MetricPerturbation d where
  val x μ ν := h x μ ν + ∂_ μ (fun y => ξ y ν) x + ∂_ ν (fun y => ξ y μ) x
  symm' x μ ν := by rw [h.symm x μ ν, add_right_comm]

/-- The components of a gauge transformed metric perturbation are `h_μν + ∂_μ ξ_ν + ∂_ν ξ_μ`. -/
lemma gaugeTransform_apply (ξ : SpaceTime d → Lorentz.CoVector d) (h : MetricPerturbation d)
    (x : SpaceTime d) (μ ν : Fin 1 ⊕ Fin d) :
    gaugeTransform ξ h x μ ν =
      h x μ ν + ∂_ μ (fun y => ξ y ν) x + ∂_ ν (fun y => ξ y μ) x := rfl

/-- A gauge transformation with constant gauge parameter does not change the metric perturbation,
since a translation of the coordinates does not change the Minkowski metric. -/
@[simp]
lemma gaugeTransform_const (a : Lorentz.CoVector d) (h : MetricPerturbation d) :
    gaugeTransform (fun _ => a) h = h := by
  ext x μ ν
  simp [gaugeTransform_apply]

/-- Two gauge transformations in a row are the gauge transformation by the sum of their gauge
parameters. -/
lemma gaugeTransform_gaugeTransform {ξ ζ : SpaceTime d → Lorentz.CoVector d}
    (hξ : ∀ μ, Differentiable ℝ (fun x => ξ x μ)) (hζ : ∀ μ, Differentiable ℝ (fun x => ζ x μ))
    (h : MetricPerturbation d) :
    gaugeTransform ξ (gaugeTransform ζ h) = gaugeTransform (ξ + ζ) h := by
  ext x μ ν
  simp only [gaugeTransform_apply, Pi.add_apply, Lorentz.CoVector.apply_add]
  rw [fun_deriv_add μ _ _ (hξ ν) (hζ ν), fun_deriv_add ν _ _ (hξ μ) (hζ μ)]
  ring

/-!

## B. Derivatives of a gauge transformed perturbation

-/

/-- The gauge transformation of a `C^n` metric perturbation by a `C^(n+1)` gauge parameter is
`C^n`. -/
lemma contDiff_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d} {h : MetricPerturbation d}
    {n : WithTop ℕ∞} (hξ : ∀ μ, ContDiff ℝ (n + 1) (fun x => ξ x μ)) (hh : ContDiff ℝ n h.val) :
    ContDiff ℝ n (gaugeTransform ξ h).val :=
  contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν =>
    ((contDiff_component hh μ ν).add (contDiff_deriv μ _ (hξ ν))).add (contDiff_deriv ν _ (hξ μ))

lemma deriv_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 2 (fun x => ξ x μ))
    (hh : ContDiff ℝ 1 h.val) (x : SpaceTime d) (ρ μ ν : Fin 1 ⊕ Fin d) :
    ∂_ ρ (fun y => gaugeTransform ξ h y μ ν) x =
      ∂_ ρ (fun y => h y μ ν) x + ∂_ ρ (∂_ μ (fun y => ξ y ν)) x
        + ∂_ ρ (∂_ ν (fun y => ξ y μ)) x := by
  have hd := (contDiff_component hh μ ν).differentiable one_ne_zero
  have hμ := differentiable_deriv μ _ (hξ ν)
  simp only [gaugeTransform_apply]
  rw [fun_deriv_add ρ _ _ (hd.fun_add hμ) (differentiable_deriv ν _ (hξ μ)),
    fun_deriv_add ρ _ _ hd hμ]

/-- A gauge transformation changes the second derivatives `∂_μ ∂_ν h_ρσ` of a metric perturbation
by `∂_μ ∂_ν ∂_ρ ξ_σ + ∂_μ ∂_ν ∂_σ ξ_ρ`. -/
lemma deriv_deriv_gaugeTransform {ξ : SpaceTime d → Lorentz.CoVector d}
    {h : MetricPerturbation d} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hh : ContDiff ℝ 2 h.val) (x : SpaceTime d) (μ ν ρ σ : Fin 1 ⊕ Fin d) :
    ∂_ μ (∂_ ν (fun y => gaugeTransform ξ h y ρ σ)) x =
      ∂_ μ (∂_ ν (fun y => h y ρ σ)) x + ∂_ μ (∂_ ν (∂_ ρ (fun y => ξ y σ))) x
        + ∂_ μ (∂_ ν (∂_ σ (fun y => ξ y ρ))) x := by
  have hh' := contDiff_component hh ρ σ
  have hd (α β : Fin 1 ⊕ Fin d) : ContDiff ℝ 2 (∂_ α (fun y => ξ y β)) :=
    contDiff_deriv α _ (hξ β)
  simp only [gaugeTransform_apply]
  rw [fun_deriv_add ν _ _ ((hh'.add (hd ρ σ)).differentiable two_ne_zero)
      ((hd σ ρ).differentiable two_ne_zero),
    fun_deriv_add ν _ _ (hh'.differentiable two_ne_zero) ((hd ρ σ).differentiable two_ne_zero)]
  beta_reduce
  rw [fun_deriv_add μ _ _
      ((differentiable_deriv ν _ hh').fun_add (differentiable_deriv ν _ (hd ρ σ)))
      (differentiable_deriv ν _ (hd σ ρ)),
    fun_deriv_add μ _ _ (differentiable_deriv ν _ hh') (differentiable_deriv ν _ (hd ρ σ))]

end MetricPerturbation

end GeneralRelativity
