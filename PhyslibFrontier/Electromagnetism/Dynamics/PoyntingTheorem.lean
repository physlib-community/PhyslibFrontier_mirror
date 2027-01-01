/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.IsExtrema
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.Dynamics.EnergyDensity
public import PhyslibFrontier.Electromagnetism.Dynamics.PoyntingVector
/-!

# Poynting's theorem

## i. Overview

Poynting's theorem is the local conservation of energy in electrodynamics. The energy density
of the field at a point, `ElectromagneticPotential.energyDensity`, changes for two reasons.
Energy flows in or out, as described by the divergence of the Poynting vector
`ElectromagneticPotential.poyntingVector`. Or the field does work on the charges. The work done
per unit volume and time is the inner product of the electric field `E` with the current
density `J`. So

`∂ₜ u + ∇ ⬝ S = - ⟪E, J⟫`,

where `u` is the energy density and `S` the Poynting vector.

We derive it from Maxwell's equations, in the form of Physlib's
`ElectromagneticPotential.IsExtrema`, in any number of space dimensions `d`. Maxwell's equations
enter through Ampère's law, which gives the time derivative of the electric field. Faraday's law,
the time derivative of the magnetic field matrix, holds for every electromagnetic potential. In
vacuum, without currents, the energy density obeys a continuity equation, like the density of a
conserved fluid.

## ii. Key results

- `ElectromagneticPotential.time_deriv_energyDensity_of_isExtrema` : the rate of change of the
  energy density from Maxwell's equations.
- `ElectromagneticPotential.poynting_theorem` : Poynting's theorem.
- `ElectromagneticPotential.poynting_theorem_of_isExtrema_zero` : Poynting's theorem in vacuum,
  the continuity equation for the energy density.

## iii. Table of contents

- A. The rate of change of the energy density
- B. Poynting's theorem

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 6.7 (Poynting's theorem, the
  conservation of energy for the electromagnetic field and charges). [ref: jackson1999classical]
* Wikipedia contributors, Poynting's theorem, section Definition (the differential form
  `-∂u/∂t = ∇·S + J·E`, with the energy density `u`, the Poynting vector `S`, the current density
  `J` and the electric field `E`). <https://en.wikipedia.org/wiki/Poynting%27s_theorem#Definition>.
  [ref: wikipedia_poynting_theorem]

-/

@[expose] public section

namespace Electromagnetism

open Space Time ContDiff

namespace ElectromagneticPotential

variable {d : ℕ}

/-!

## A. The rate of change of the energy density

-/

/-- Where the electromagnetic potential solves Maxwell's equations, the energy density changes at
a rate set by the fields and their spatial derivatives, minus the power per unit volume that the
electric field delivers to the current. -/
lemma time_deriv_energyDensity_of_isExtrema (𝓕 : FreeSpace) {A : ElectromagneticPotential d}
    (hA : ContDiff ℝ ∞ A) {J : LorentzCurrentDensity d} (hJ : ContDiff ℝ ∞ J)
    (h : IsExtrema 𝓕 A J) (t : Time) (x : Space d) :
    ∂ₜ (fun t => A.energyDensity 𝓕 t x) t = 1 / 𝓕.μ₀ *
      (∑ i, A.electricField 𝓕.c t x i * ∑ j, ∂[j] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x +
        ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) * ∂[i] (A.electricField 𝓕.c t · j) x) -
      ∑ i, A.electricField 𝓕.c t x i * J.currentDensity 𝓕.c t x i := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  rw [time_deriv_energyDensity 𝓕 hA2]
  simp only [time_deriv_electricField_of_isExtrema hA J hJ h, time_deriv_magneticFieldMatrix A hA2]
  have g1 : 𝓕.ε₀ * ∑ i, A.electricField 𝓕.c t x i *
      (1 / (𝓕.μ₀ * 𝓕.ε₀) * ∑ j, ∂[j] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x -
        1 / 𝓕.ε₀ * J.currentDensity 𝓕.c t x i) =
      1 / 𝓕.μ₀ * ∑ i, A.electricField 𝓕.c t x i *
        ∑ j, ∂[j] (A.magneticFieldMatrix 𝓕.c t · (j, i)) x -
      ∑ i, A.electricField 𝓕.c t x i * J.currentDensity 𝓕.c t x i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  have g2 : ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) *
      (∂[i] (A.electricField 𝓕.c t · j) x - ∂[j] (A.electricField 𝓕.c t · i) x) =
      2 * ∑ i, ∑ j, A.magneticFieldMatrix 𝓕.c t x (i, j) *
        ∂[i] (A.electricField 𝓕.c t · j) x := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    linear_combination (-1 : ℝ) * sum_magneticFieldMatrix_mul_deriv_electricField_swap 𝓕.c A t x
  rw [g1, g2]
  field_simp
  ring

/-!

## B. Poynting's theorem

-/

open scoped InnerProductSpace in
/-- By Poynting's theorem, the energy density of the electromagnetic field changes only because
energy flows in or out, or because the field does work on charges. -/
lemma poynting_theorem (𝓕 : FreeSpace)
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) {J : LorentzCurrentDensity d}
    (hJ : ContDiff ℝ ∞ J) (h : IsExtrema 𝓕 A J) (t : Time) (x : Space d) :
    ∂ₜ (fun t => A.energyDensity 𝓕 t x) t + (∇ ⬝ A.poyntingVector 𝓕 t) x =
      - ⟪A.electricField 𝓕.c t x, J.currentDensity 𝓕.c t x⟫_ℝ := by
  have hIJ : ⟪A.electricField 𝓕.c t x, J.currentDensity 𝓕.c t x⟫_ℝ =
      ∑ i, A.electricField 𝓕.c t x i * J.currentDensity 𝓕.c t x i := by
    simp [PiLp.inner_apply, mul_comm]
  rw [time_deriv_energyDensity_of_isExtrema 𝓕 hA hJ h,
    div_poyntingVector_eq_neg_electricField_mul_deriv_add_magneticFieldMatrix_mul_deriv
      𝓕 (hA.of_le ENat.LEInfty.out), hIJ]
  ring

/-- In vacuum, without charges and currents, the energy density of the electromagnetic field
changes only because energy flows in or out. -/
lemma poynting_theorem_of_isExtrema_zero (𝓕 : FreeSpace)
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (h : IsExtrema 𝓕 A 0) (t : Time)
    (x : Space d) :
    ∂ₜ (fun t => A.energyDensity 𝓕 t x) t + (∇ ⬝ A.poyntingVector 𝓕 t) x = 0 := by
  rw [poynting_theorem 𝓕 hA contDiff_zero_fun h]
  simp only [neg_eq_zero, LorentzCurrentDensity.currentDensity]
  exact inner_zero_right _

end ElectromagneticPotential

end Electromagnetism
