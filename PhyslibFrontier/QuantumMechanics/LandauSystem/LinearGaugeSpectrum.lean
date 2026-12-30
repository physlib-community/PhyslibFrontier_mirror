/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.LandauSystem.EnergyLevel
public import PhyslibFrontier.QuantumMechanics.LandauSystem.GaugeTransformation
public import PhyslibFrontier.QuantumMechanics.LandauSystem.GaussianVacuum
/-!

# Landau levels in linear gauges

## i. Overview

The symmetric gauge admits a Gaussian vacuum. A quadratic gauge transformation relates
this gauge to every member of the linear gauge family, including the Landau gauge.

## ii. Key results

- `LandauSystem.hamiltonian_hasEigenvalue_iff_linearGauge` characterizes the Schwartz
  point spectrum without assuming the existence of a vacuum.

## iii. Table of contents

- A. Point spectrum in the linear gauge family

## iv. References

* David Tong, Lectures on the Quantum Hall Effect, equation (1.16),
  https://arxiv.org/pdf/1606.06687#page=18. [ref: tong2016hall]

-/

@[expose] public section

noncomputable section

namespace QuantumMechanics.LandauSystem

open Module.End

variable (m q B t : ℝ) (hm : 0 < m)

/-!

## A. Point spectrum in the linear gauge family

-/

/-- For positive charge times field the symmetric gauge has precisely the Landau levels
as eigenvalues on Schwartz wavefunctions. -/
lemma hamiltonian_hasEigenvalue_iff_linearGauge_one_half (hqB : 0 < q * B) (E : ℂ) :
    let T := linearGauge m q B (1 / 2) hm
    HasEigenvalue T.hamiltonian.toLinearMap E ↔ ∃ n : ℕ, E = T.energyLevel n := by
  intro T
  exact T.hamiltonian_hasEigenvalue_iff hqB (T.gaussianVacuum_ne_zero hqB)
    (loweringOperator_gaussianVacuum m q B hm hqB) E

/-- For positive charge times field every linear gauge has exactly the Landau levels
as eigenvalues on Schwartz wavefunctions. -/
lemma hamiltonian_hasEigenvalue_iff_linearGauge (h : 0 < q * B) (E : ℂ) :
    HasEigenvalue (linearGauge m q B t hm).hamiltonian.toLinearMap E ↔
      ∃ n : ℕ, E = (linearGauge m q B t hm).energyLevel n := by
  let G := GaugeTransformation.betweenLinearGauges m q B (1 / 2) t hm
  rw [G.hamiltonian_hasEigenvalue_iff]
  exact hamiltonian_hasEigenvalue_iff_linearGauge_one_half m q B hm h E

end QuantumMechanics.LandauSystem
