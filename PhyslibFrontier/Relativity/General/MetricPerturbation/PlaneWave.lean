/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.MetricPerturbation.OfPolarizations
public import PhyslibFrontier.SpaceAndTime.SpaceTime.PlaneProfile
/-!

# Plane gravitational waves

## i. Overview

We take independent real plus and cross profiles of `ct - s z`. This ansatz is transverse
traceless and satisfies harmonic gauge for any slope `s`. The vacuum equations require
`s = 1` or `s = -1` unless both second profile derivatives vanish. The two signs describe
propagation at light speed along the positive and negative third axis respectively.

The tidal curvature records both second derivatives. In particular, gauge transformations
between waves of the same slope preserve both signals, even though the profiles themselves
may contain constant or linear terms invisible to these measurements.

## ii. Key results

- `planeWave` : the two-profile perturbation.
- `linearizedEinsteinTensor_planeWave_eq_zero_iff` : the vacuum dispersion condition.
- `linearizedEinsteinTensor_planeWave_eq_zero` : vacuum solutions with arbitrary null profiles.
- `deriv_deriv_eq_of_gaugeTransform_planeWave` : gauge invariance of the two tidal signals.

## iii. Table of contents

- A. Plane wave ansatz
- B. Vacuum propagation
- C. Tidal signals

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2.1,
  transverse traceless gauge, and Section 3, tidal effects of the two polarizations.
  <https://arxiv.org/pdf/gr-qc/0501041#page=8> and <https://arxiv.org/pdf/gr-qc/0501041#page=16>.
  [ref: flanagan_hughes_2005]

-/

@[expose] public section

namespace GeneralRelativity.MetricPerturbation

open SpaceTime Sum

/-!

## A. Plane wave ansatz

-/

/-- A plane metric perturbation whose plus profile `p` and cross profile `q` share the
argument `ct - s z`, where `ct` is the time coordinate and `z` is the third spatial coordinate.
The parameter `s` is the slope of a constant-phase line in the `(z, ct)` plane. -/
noncomputable def planeWave (s : ℝ) (p q : ℝ → ℝ) : MetricPerturbation 3 :=
  ofPolarizations (planeProfile s p) (planeProfile s q)

variable (s : ℝ) (p q : ℝ → ℝ)

lemma planeWave_eq_ofPolarizations :
    planeWave s p q = ofPolarizations (planeProfile s p) (planeProfile s q) := rfl

/-- The first transverse diagonal component of the plane-wave metric perturbation
gives the plus waveform. -/
@[simp]
lemma planeWave_plus (x : SpaceTime 3) :
    planeWave s p q x (inr 0) (inr 0) = planeProfile s p x := by
  rw [planeWave_eq_ofPolarizations, ofPolarizations_plus]

/-- The transverse off-diagonal component of the plane-wave metric perturbation
gives the cross waveform. -/
@[simp]
lemma planeWave_cross (x : SpaceTime 3) :
    planeWave s p q x (inr 0) (inr 1) = planeProfile s q x := by
  rw [planeWave_eq_ofPolarizations, ofPolarizations_cross]

/-- At fixed phase slope a plane metric perturbation uniquely determines its plus and
cross profiles. -/
lemma planeWave_injective : Function.Injective
    (fun a : (ℝ → ℝ) × (ℝ → ℝ) => planeWave s a.1 a.2) := by
  intro a b h
  apply Prod.ext <;> apply planeProfile_injective s <;> funext x
  · simpa using congrArg (fun k : MetricPerturbation 3 => k x (inr 0) (inr 0)) h
  · simpa using congrArg (fun k : MetricPerturbation 3 => k x (inr 0) (inr 1)) h

/-- The plane metric perturbation built from plus and cross polarizations is transverse
traceless. -/
lemma transverseTraceless_planeWave : (planeWave s p q).TransverseTraceless :=
  transverseTraceless_ofPolarizations _ _

variable {p q}

lemma contDiff_planeWave {n : WithTop ℕ∞} (hp : ContDiff ℝ n p) (hq : ContDiff ℝ n q) :
    ContDiff ℝ n (planeWave s p q).val :=
  contDiff_ofPolarizations (contDiff_planeProfile s hp) (contDiff_planeProfile s hq)

/-- The plane metric perturbation built from plus and cross polarizations satisfies
harmonic gauge for any common phase slope. -/
lemma harmonicGauge_planeWave (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) :
    (planeWave s p q).HarmonicGauge := by
  have dp := hp.differentiable one_ne_zero
  have dq := hq.differentiable one_ne_zero
  exact harmonicGauge_ofPolarizations ((contDiff_planeProfile s hp).differentiable one_ne_zero)
    (deriv_planeProfile_first_transverse_eq_zero s dp)
    (deriv_planeProfile_second_transverse_eq_zero s dp)
    (deriv_planeProfile_first_transverse_eq_zero s dq)
    (deriv_planeProfile_second_transverse_eq_zero s dq)

/-!

## B. Vacuum propagation

-/

/-- A plane gravitational wave solves the linearized vacuum Einstein equations exactly when
its phase gradient is null or its plus and cross profiles both have vanishing second derivatives. -/
lemma linearizedEinsteinTensor_planeWave_eq_zero_iff (hp : ContDiff ℝ 2 p)
    (hq : ContDiff ℝ 2 q) :
    (∀ x μ ν, (planeWave s p q).linearizedEinsteinTensor x μ ν = 0) ↔
      s ^ 2 = 1 ∨ (_root_.deriv (_root_.deriv p) = 0 ∧ _root_.deriv (_root_.deriv q) = 0) := by
  rw [planeWave_eq_ofPolarizations, linearizedEinsteinTensor_ofPolarizations_eq_zero_iff
    (contDiff_planeProfile s hp) (contDiff_planeProfile s hq)
    (harmonicGauge_planeWave s (hp.of_le (by decide)) (hq.of_le (by decide))),
    dAlembertian_planeProfile_eq_zero_iff s hp, dAlembertian_planeProfile_eq_zero_iff s hq,
    or_and_left]

/-- A plane metric perturbation built from plus and cross profiles traveling together
at light speed solves the linearized vacuum Einstein equations. -/
lemma linearizedEinsteinTensor_planeWave_eq_zero {s : ℝ} (hs : s ^ 2 = 1)
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (x : SpaceTime 3) (μ ν : Fin 1 ⊕ Fin 3) :
    (planeWave s p q).linearizedEinsteinTensor x μ ν = 0 :=
  (linearizedEinsteinTensor_planeWave_eq_zero_iff s hp hq).mpr (Or.inl hs) x μ ν

/-!

## C. Tidal signals

-/

/-- The first transverse diagonal tidal component measures minus half the second derivative
of the plus profile. -/
lemma linearizedRiemannTensor_planeWave_plus (hp : ContDiff ℝ 2 p) (x : SpaceTime 3) :
    (planeWave s p q).linearizedRiemannTensor x (inl 0) (inr 0) (inl 0) (inr 0) =
      -(1 / 2) * planeProfile s (_root_.deriv (_root_.deriv p)) x := by
  rw [(transverseTraceless_planeWave s p q).linearizedRiemannTensor_time]
  simp only [planeWave_plus, deriv_deriv_planeProfile_time s hp]

/-- The transverse off-diagonal tidal component measures minus half the second derivative
of the cross profile. -/
lemma linearizedRiemannTensor_planeWave_cross (hq : ContDiff ℝ 2 q) (x : SpaceTime 3) :
    (planeWave s p q).linearizedRiemannTensor x (inl 0) (inr 0) (inl 0) (inr 1) =
      -(1 / 2) * planeProfile s (_root_.deriv (_root_.deriv q)) x := by
  rw [(transverseTraceless_planeWave s p q).linearizedRiemannTensor_time]
  simp only [planeWave_cross, deriv_deriv_planeProfile_time s hq]

/-- Gauge-related plane waves of the same slope have identical second profile derivatives
in both polarizations. -/
lemma deriv_deriv_eq_of_gaugeTransform_planeWave {ξ : SpaceTime 3 → Lorentz.CoVector 3}
    {p' q' : ℝ → ℝ} (hξ : ∀ μ, ContDiff ℝ 3 (fun x => ξ x μ))
    (hp : ContDiff ℝ 2 p) (hq : ContDiff ℝ 2 q) (hp' : ContDiff ℝ 2 p') (hq' : ContDiff ℝ 2 q')
    (hg : gaugeTransform ξ (planeWave s p q) = planeWave s p' q') :
    _root_.deriv (_root_.deriv p) = _root_.deriv (_root_.deriv p') ∧
    _root_.deriv (_root_.deriv q) = _root_.deriv (_root_.deriv q') := by
  rw [planeWave_eq_ofPolarizations, planeWave_eq_ofPolarizations] at hg
  have he := deriv_deriv_eq_of_gaugeTransform_ofPolarizations hξ
    (contDiff_planeProfile s hp) (contDiff_planeProfile s hq) hg
  rw [deriv_deriv_planeProfile_time s hp, deriv_deriv_planeProfile_time s hq,
    deriv_deriv_planeProfile_time s hp', deriv_deriv_planeProfile_time s hq'] at he
  exact ⟨planeProfile_injective s he.1, planeProfile_injective s he.2⟩

end GeneralRelativity.MetricPerturbation
