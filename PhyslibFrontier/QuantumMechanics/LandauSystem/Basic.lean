/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Operators.Commutation
/-!

# A planar charged particle in a uniform magnetic field

## i. Overview

The Landau problem describes a spinless particle moving in a plane perpendicular to a
uniform magnetic field. We allow any real vector potential of temperate growth with
the prescribed curl. This growth condition keeps multiplication by the potential and
all products of kinetic momenta defined on Schwartz wavefunctions.

The indices zero and one refer to the horizontal and vertical axes respectively.
We use signed charge rather than the magnitude of the electron charge.

## ii. Key results

- `LandauSystem.linearGauge` includes the Landau and symmetric gauges.

## iii. Table of contents

- A. The Landau system and its gauges

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, equations (1.14)–(1.15),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

open QuantumMechanics

/-!

## A. The Landau system and its gauges

-/

/-- A charged particle in a plane with a vector potential of constant curl. -/
structure QuantumMechanics.LandauSystem where
  /-- Particle mass. -/
  mass : ℝ
  /-- The particle is massive. -/
  mass_pos : 0 < mass
  /-- Signed electric charge. -/
  charge : ℝ
  /-- Signed normal magnetic field. -/
  field : ℝ
  /-- Cartesian components of the vector potential. -/
  potential : Fin 2 → Space 2 → ℝ
  /-- The vector potential and its derivatives grow at most polynomially. -/
  growth : ∀ i, (potential i).HasTemperateGrowth
  /-- The curl of the potential is the uniform field. -/
  curl : ∀ x, ∂[0] (potential 1) x - ∂[1] (potential 0) x = field

namespace QuantumMechanics.LandauSystem

/-- A family of gauges for mass `m`, charge `q` and field `B`.
The parameter `t` gives the Landau gauge at zero and the symmetric gauge at one half. -/
def linearGauge (m q B t : ℝ) (hm : 0 < m) : LandauSystem where
  mass := m
  mass_pos := hm
  charge := q
  field := B
  potential := ![(-t * B) • (Space.coordCLM (1 : Fin 2) : Space 2 → ℝ),
    ((1 - t) * B) • (Space.coordCLM (0 : Fin 2) : Space 2 → ℝ)]
  growth := by
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩ <;> simp only [Matrix.cons_val_zero,
      Matrix.cons_val_one] <;> fun_prop
  curl x := by
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Space.deriv_const_smul _
      (ContinuousLinearMap.differentiable _), Pi.smul_apply, smul_eq_mul]
    simp [Space.deriv_eq, ContinuousLinearMap.fderiv, Space.coordCLM_apply, Space.coord_apply]
    ring

end QuantumMechanics.LandauSystem
