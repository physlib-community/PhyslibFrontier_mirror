/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Thermodynamics.Temperature.Basic

/-!
# Inverse temperatures of temperatures

## i. Overview

Every nonnegative real number is the inverse temperature of some temperature, at a fixed Boltzmann
constant.

## ii. Key results

* `Temperature.exists_β_eq` says that every nonnegative real number is an inverse temperature.

## iii. Table of contents

- A. Inverse temperatures

## iv. References

* Wikipedia contributors, Thermodynamic beta (the inverse temperature `β = 1 / (k_B T)`).
  <https://en.wikipedia.org/wiki/Thermodynamic_beta>. [ref: wikipedia_thermodynamic_beta]
-/

@[expose] public section

namespace Temperature

variable (kB : BoltzmannConstant)

/-! ## A. Inverse temperatures -/

/-- Every nonnegative real number is the inverse temperature of some temperature. The value zero is
reached only by the zero temperature, where Physlib sets the inverse temperature to zero. -/
lemma exists_β_eq {β : ℝ} (hβ : 0 ≤ β) : ∃ T : Temperature, (T.β kB : ℝ) = β :=
  ⟨ofβ kB (Real.toNNReal β), by rw [β_ofβ]; exact Real.coe_toNNReal _ hβ⟩

end Temperature
