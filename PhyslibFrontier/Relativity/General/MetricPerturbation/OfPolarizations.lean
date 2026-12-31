/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.TransverseTraceless
/-!

# The two transverse traceless polarizations

## i. Overview

For waves along the third spatial axis, the first transverse diagonal component gives
the plus field and the transverse off-diagonal component gives the cross field. We construct
the perturbation from arbitrary such fields and determine when it solves the linearized
vacuum equations in harmonic gauge.

## ii. Key results

- `TransverseTraceless.eq_ofPolarizations` : reconstruction from the two transverse fields.
- `ofPolarizations_injective` : uniqueness of the plus and cross fields.
- `harmonicGauge_ofPolarizations_iff` : the two transverse derivative constraints.
- `linearizedEinsteinTensor_ofPolarizations_eq_zero_iff` : independent vacuum wave equations.

## iii. Table of contents

- A. Plus and cross polarizations
- B. Harmonic gauge
- C. Vacuum field equations
- D. Tidal curvature

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2.1,
  transverse traceless gauge, and Section 3, tidal effects of the two polarizations.
  <https://arxiv.org/pdf/gr-qc/0501041#page=8> and <https://arxiv.org/pdf/gr-qc/0501041#page=16>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

open SpaceTime Sum
open scoped minkowskiMatrix

namespace GeneralRelativity.MetricPerturbation

/-!

## A. Plus and cross polarizations

-/

/-- The transverse perturbation with plus field `p` and cross field `q` in the first two
spatial directions. -/
noncomputable def ofPolarizations (p q : SpaceTime 3 → ℝ) : MetricPerturbation 3 where
  val x μ ν :=
    if μ = inr 0 ∧ ν = inr 0 then p x
    else if μ = inr 1 ∧ ν = inr 1 then -p x
    else if (μ = inr 0 ∧ ν = inr 1) ∨ (μ = inr 1 ∧ ν = inr 0) then q x
    else 0
  symm' x μ ν := by simp only [and_comm, or_comm]

variable (p q : SpaceTime 3 → ℝ)

lemma ofPolarizations_apply (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    ofPolarizations p q x μ ν =
      if μ = inr 0 ∧ ν = inr 0 then p x
      else if μ = inr 1 ∧ ν = inr 1 then -p x
      else if (μ = inr 0 ∧ ν = inr 1) ∨ (μ = inr 1 ∧ ν = inr 0) then q x
      else 0 := rfl

/-- The first transverse diagonal component measures the plus polarization. -/
@[simp]
lemma ofPolarizations_plus (x : SpaceTime 3) : ofPolarizations p q x (inr 0) (inr 0) = p x := by
  simp [ofPolarizations_apply]

/-- The transverse off-diagonal component measures the cross polarization. -/
@[simp]
lemma ofPolarizations_cross (x : SpaceTime 3) : ofPolarizations p q x (inr 0) (inr 1) = q x := by
  simp [ofPolarizations_apply]

/-- Every pair of polarization fields gives a transverse traceless perturbation. -/
lemma transverseTraceless_ofPolarizations : (ofPolarizations p q).TransverseTraceless where
  temporal x ν := by simp [ofPolarizations_apply]
  longitudinal x ν := by simp [ofPolarizations_apply]
  trace_eq_zero := by
    funext x
    simp [trace_eq_sum, Fintype.sum_sum_type, Fin.sum_univ_three, ofPolarizations_apply]

/-- Every transverse traceless perturbation is determined by its plus and cross components. -/
lemma TransverseTraceless.eq_ofPolarizations (ht : h.TransverseTraceless) :
    h = ofPolarizations (fun x => h x (inr 0) (inr 0)) (fun x => h x (inr 0) (inr 1)) := by
  ext x μ ν
  have hc := h.symm x (inr 1) (inr 0)
  have ht' (i) := (h.symm x i (inl 0)).trans (ht.temporal x i)
  have hl' (i) := (h.symm x i (inr 2)).trans (ht.longitudinal x i)
  rcases μ with i | i <;> rcases ν with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [ofPolarizations_apply, ht.temporal, ht.longitudinal, ht.diagonal, ht', hl', hc]

/-- Distinct pairs of polarization fields give distinct perturbations. -/
lemma ofPolarizations_injective : Function.Injective
    (fun a : (SpaceTime 3 → ℝ) × (SpaceTime 3 → ℝ) => ofPolarizations a.1 a.2) := by
  intro a b hab
  apply Prod.ext <;> funext x
  · simpa using congrArg (fun k : MetricPerturbation 3 => k x (inr 0) (inr 0)) hab
  · simpa using congrArg (fun k : MetricPerturbation 3 => k x (inr 0) (inr 1)) hab

variable {p q}

lemma contDiff_ofPolarizations {n : WithTop ℕ∞} (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (ofPolarizations p q).val := by
  refine contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν => ?_
  simp only [ofPolarizations_apply]
  split_ifs <;> first | exact hp | exact hp.neg | exact hq | exact contDiff_const

/-!

## B. Harmonic gauge

-/

/-- Harmonic gauge for the two polarizations is equivalent to two transverse derivative
constraints. -/
lemma harmonicGauge_ofPolarizations_iff (hp : Differentiable ℝ p) :
    (ofPolarizations p q).HarmonicGauge ↔
      (∀ x, ∂_ (inr 0) p x = -∂_ (inr 1) q x) ∧
      (∀ x, ∂_ (inr 0) q x = ∂_ (inr 1) p x) := by
  have ht := transverseTraceless_ofPolarizations p q
  have hn : ∂_ (inr 1) (fun x => -p x) = fun x => -∂_ (inr 1) p x := by
    simpa using deriv_const_mul (inr 1) (-1) hp
  constructor
  · intro hg
    constructor <;> intro x
    · have hx := hg x (inr 0)
      simp [ht.traceReverse_eq, ht.divergence_eq, ofPolarizations_apply] at hx
      linarith
    · have hx := hg x (inr 1)
      simp [ht.traceReverse_eq, ht.divergence_eq, ofPolarizations_apply, hn] at hx
      linarith
  · rintro ⟨hx, hy⟩ x ν
    rw [ht.traceReverse_eq, ht.divergence_eq]
    rcases ν with i | i <;> fin_cases i <;>
      simp [ofPolarizations_apply, hn, hx, hy]

/-- Polarization fields with no transverse variation give a perturbation in harmonic gauge. -/
lemma harmonicGauge_ofPolarizations (hp : Differentiable ℝ p)
    (hp₀ : ∂_ (inr 0) p = 0) (hp₁ : ∂_ (inr 1) p = 0)
    (hq₀ : ∂_ (inr 0) q = 0) (hq₁ : ∂_ (inr 1) q = 0) :
    (ofPolarizations p q).HarmonicGauge := by
  rw [harmonicGauge_ofPolarizations_iff hp]
  simp [hp₀, hp₁, hq₀, hq₁]

/-!

## C. Vacuum field equations

-/

/-- The wave operator acts independently on the plus and cross fields. -/
lemma dAlembertian_ofPolarizations (hp : ContDiff ℝ 2 p) (x : SpaceTime 3)
    (μ ν : Fin 1 ⊕ Fin 3) :
    dAlembertian (fun y => ofPolarizations p q y μ ν) x =
      ofPolarizations (dAlembertian p) (dAlembertian q) x μ ν := by
  have hn : dAlembertian (fun y => -p y) = -dAlembertian p := by
    simpa [Pi.neg_def] using dAlembertian_const_smul (-1 : ℝ) hp
  have hz : dAlembertian (fun _ : SpaceTime 3 => (0 : ℝ)) = 0 := by
    funext y
    simp [dAlembertian_apply, SpaceTime.deriv_eq]
  simp only [ofPolarizations_apply]
  split_ifs <;> simp [hn, hz]

/-- In harmonic gauge the linearized Einstein tensor of a transverse traceless field is
minus half the perturbation built from the wave operators on the two polarizations. -/
lemma linearizedEinsteinTensor_ofPolarizations (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hg : (ofPolarizations p q).HarmonicGauge) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (ofPolarizations p q).linearizedEinsteinTensor x μ ν =
      -(1 / 2) * ofPolarizations (dAlembertian p) (dAlembertian q) x μ ν := by
  rw [hg.linearizedEinsteinTensor_eq (contDiff_ofPolarizations hp hq),
    (transverseTraceless_ofPolarizations p q).traceReverse_eq, dAlembertian_ofPolarizations hp]

/-- In harmonic gauge the transverse traceless perturbation solves the vacuum equations
exactly when both polarizations solve the homogeneous wave equation. -/
lemma linearizedEinsteinTensor_ofPolarizations_eq_zero_iff (hp : ContDiff ℝ 2 p)
    (hq : ContDiff ℝ 2 q) (hg : (ofPolarizations p q).HarmonicGauge) :
    (∀ x μ ν, (ofPolarizations p q).linearizedEinsteinTensor x μ ν = 0) ↔
      dAlembertian p = 0 ∧ dAlembertian q = 0 := by
  simp only [linearizedEinsteinTensor_ofPolarizations hp hq hg, mul_eq_zero]
  constructor
  · intro hv
    constructor <;> funext x
    · simpa using hv x (inr 0) (inr 0)
    · simpa using hv x (inr 0) (inr 1)
  · rintro ⟨hp', hq'⟩ x μ ν
    simp [hp', hq', ofPolarizations_apply]

/-!

## D. Tidal curvature

-/

/-- Gauge-related transverse traceless fields have identical second time derivatives
in both polarizations. -/
lemma deriv_deriv_eq_of_gaugeTransform_ofPolarizations
    {ξ : SpaceTime 3 → Lorentz.CoVector 3} {p' q' : SpaceTime 3 → ℝ}
    (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ)) (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q)
    (hg : gaugeTransform ξ (ofPolarizations p q) = ofPolarizations p' q') :
    ∂_ (inl 0) (∂_ (inl 0) p) = ∂_ (inl 0) (∂_ (inl 0) p') ∧
    ∂_ (inl 0) (∂_ (inl 0) q) = ∂_ (inl 0) (∂_ (inl 0) q') := by
  have he (x : SpaceTime 3) (j : Fin 3) :=
    linearizedRiemannTensor_gaugeTransform hξ (contDiff_ofPolarizations hp hq) x
      (inl 0) (inr 0) (inl 0) (inr j)
  simp only [hg, (transverseTraceless_ofPolarizations _ _).linearizedRiemannTensor_time] at he
  constructor <;> funext x
  · have hx := he x 0
    simp only [ofPolarizations_plus] at hx
    linarith
  · have hx := he x 1
    simp only [ofPolarizations_cross] at hx
    linarith

end GeneralRelativity.MetricPerturbation
