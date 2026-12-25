/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Basic
/-!

# Boosts and rapidity

## i. Overview

Physlib's boost `LorentzGroup.boost i β hβ` along the spatial axis `i` has speed `β`, with
`|β| < 1`, and Lorentz factor `LorentzGroup.γ β`. Its time-space entries are `-γ β * β`. For the
speed `β = tanh r` of rapidity `r`, Physlib shows that the Lorentz factor is `cosh r`
(`LorentzGroup.γ_tanh`). In this module we add the companion identity `γ β * β = sinh r`. So the
boost of rapidity `r` has the entries `cosh r` and `-sinh r`.

## ii. Key results

- `LorentzGroup.γ_tanh_mul_tanh` : the Lorentz factor times the speed is `sinh r` for the speed
  `tanh r` of rapidity `r`.

## iii. Table of contents

- A. The Lorentz factor and rapidity

## iv. References

* Wikipedia, Rapidity, section Lorentz boost, subsection Hyperbolic functions, `γ = cosh w` and
  `β γ = sinh w` for the rapidity `w`.
  <https://en.wikipedia.org/wiki/Rapidity#Hyperbolic_functions>. [ref: wikipedia_rapidity]

-/

@[expose] public section

namespace LorentzGroup

/-!

## A. The Lorentz factor and rapidity

-/

/-- For the speed `tanh r` of rapidity `r`, the Lorentz factor times the speed is `sinh r`. -/
lemma γ_tanh_mul_tanh (r : ℝ) : γ (Real.tanh r) * Real.tanh r = Real.sinh r := by
  rw [γ_tanh, Real.tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (Real.cosh_pos r).ne']

end LorentzGroup
