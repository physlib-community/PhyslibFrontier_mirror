/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Dynamics.PoyntingTheorem
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.StandingWave.Basic
/-!

# Energy conservation for the standing wave

## i. Overview

The standing wave in front of a plane mirror, `PlaneMirror.standingWaveX`, solves Maxwell's
equations in vacuum. So Poynting's theorem in vacuum applies to it. The energy density at a point
changes only because energy flows towards or away from the point.

The incident and reflected waves travel along the `x`-axis, the normal of the mirror. The
`x`-coordinate of a point `x` is `x 0`. The Poynting vector of the standing wave points along the
`x`-axis, and its component `0` depends on position only through `x 0`. So the divergence of the
Poynting vector is the derivative of this component along the `x`-axis. Write `k` for the wave
number and `𝓕.c` for the speed of light. Write `E₀ i` and `φ i` for the amplitude and phase of the
`i`-th component of the incident electric field along the mirror. Write `𝓕.ε₀` for the permittivity
of free space and `t.val` for the time `t` as a real number. The derivative of the component `0` of
the Poynting vector is
`2 * k * 𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 * sin (2 * (k * 𝓕.c * t.val + φ i)) * cos (2 * (k * x 0))`. The
energy density at a point therefore changes at minus this rate. This rate vanishes on the planes
`2 * k * x 0 = (2 * m + 1) * π / 2`, for integers `m`, where the energy density is stationary.

## ii. Key results

- `PlaneMirror.standingWaveX_time_deriv_energyDensity_add_deriv_poyntingVector_zero_eq_zero` :
  the energy density of the standing wave obeys a continuity equation along the `x`-axis.
- `PlaneMirror.standingWaveX_deriv_poyntingVector_zero` : the derivative along the `x`-axis of
  the component of the Poynting vector of the standing wave along that axis.
- `PlaneMirror.standingWaveX_time_deriv_energyDensity` : the rate of change of the energy density
  of the standing wave.

## iii. Table of contents

- A. The continuity equation
- B. The rate of change of the energy density

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem) and
  section 8.6 (Resonant Cavities: standing waves between two conducting end faces).
  [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open ElectromagneticPotential Space Time

namespace PlaneMirror

variable {d : ℕ}

/-!

## A. The continuity equation

-/

/-- The energy density of the standing wave in front of a plane mirror increases at a point
exactly as fast as the energy flux along the normal of the mirror decreases along the normal. -/
lemma standingWaveX_time_deriv_energyDensity_add_deriv_poyntingVector_zero_eq_zero
    (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0) (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    ∂ₜ (fun t => (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x) t +
      ∂[0] (fun y => (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t y 0) x = 0 := by
  have h := poynting_theorem_of_isExtrema_zero 𝓕
    (standingWaveX_contDiff 𝓕 k E₀ φ) (standingWaveX_isExtrema 𝓕 hk E₀ φ) t x
  rw [← h]
  congr 1
  simp only [Space.div, Fin.sum_univ_succ, standingWaveX_poyntingVector_succ]
  simp

/-!

## B. The rate of change of the energy density

-/

/-- The rate at which the energy flux of the standing wave in front of a plane mirror changes
along the normal of the mirror varies in space like a cosine of twice the phase in space, and in
time like a sine of twice the phase in time. -/
lemma standingWaveX_deriv_poyntingVector_zero (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    ∂[0] (fun y => (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t y 0) x =
      2 * k * 𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 * Real.sin (2 * (k * 𝓕.c * t.val + φ i)) *
        Real.cos (2 * (k * x 0)) := by
  have hS : (fun y => (standingWaveX 𝓕 k E₀ φ).poyntingVector 𝓕 t y 0) =
      fun y : Space d.succ => (𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 *
        Real.sin (2 * (k * 𝓕.c * t.val + φ i))) * Real.sin (2 * (k * y 0)) := by
    funext y
    rw [standingWaveX_poyntingVector_zero _ hk]
    simp only [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hcoord : HasFDerivAt (fun y : Space d.succ => y 0) (Space.coordCLM 0) x := by
    have hfun : (fun y : Space d.succ => y 0) = ⇑(Space.coordCLM (d := d.succ) 0) :=
      funext fun y => by rw [Space.coordCLM_apply, Space.coord_apply]
    rw [hfun]
    exact (Space.coordCLM (d := d.succ) 0).hasFDerivAt
  have hsin := ((hcoord.const_mul k).const_mul 2).sin
  have hb : Space.coordCLM (d := d.succ) 0 (Space.basis 0) = 1 := by
    rw [Space.coordCLM_apply, Space.coord_apply]
    simp
  rw [hS, Space.deriv_eq_fderiv_basis, fderiv_const_mul hsin.differentiableAt, hsin.fderiv]
  simp only [_root_.smul_apply, hb, mul_one, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The energy density of the standing wave in front of a plane mirror changes at a rate that
oscillates in time at twice the wave's frequency, with an amplitude that varies along the normal
of the mirror like a cosine of twice the phase in space. -/
lemma standingWaveX_time_deriv_energyDensity (𝓕 : FreeSpace) {k : ℝ} (hk : k ≠ 0)
    (E₀ φ : Fin d → ℝ) (t : Time) (x : Space d.succ) :
    ∂ₜ (fun t => (standingWaveX 𝓕 k E₀ φ).energyDensity 𝓕 t x) t =
      -(2 * k * 𝓕.ε₀ * 𝓕.c * ∑ i, E₀ i ^ 2 * Real.sin (2 * (k * 𝓕.c * t.val + φ i)) *
        Real.cos (2 * (k * x 0))) := by
  rw [← standingWaveX_deriv_poyntingVector_zero 𝓕 hk E₀ φ t x]
  exact eq_neg_of_add_eq_zero_left
    (standingWaveX_time_deriv_energyDensity_add_deriv_poyntingVector_zero_eq_zero 𝓕 hk E₀ φ t x)

end PlaneMirror

end Electromagnetism
