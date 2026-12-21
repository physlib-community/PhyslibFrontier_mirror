/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
/-!

# Time dependence of the curl of the current density

## i. Overview

The curl `∇ × J` of the current density appears in the London theory of superconductors and in the
wave equation for the magnetic field. To take its time derivative at a fixed point, it must be
differentiable in time. Here we show that it is, for a twice differentiable Lorentz current
density.

## ii. Key results

- `Electromagnetism.LorentzCurrentDensity.curl_currentDensity_differentiable_time` : at a fixed
  point, the curl of the current density is differentiable in time.

## iii. Table of contents

- A. Differentiability of the curl of the current density

## iv. References

* None.

-/

@[expose] public section

namespace Electromagnetism

open Space

namespace LorentzCurrentDensity

/-!

## A. Differentiability of the curl of the current density

-/

/-- At a fixed point of space, the curl `∇ × J` of the current density of a twice differentiable
Lorentz current density is differentiable in time. -/
lemma curl_currentDensity_differentiable_time {c : SpeedOfLight} {J : LorentzCurrentDensity 3}
    (hJ : ContDiff ℝ 2 J) (x : Space) :
    Differentiable ℝ (fun t => (∇ ⨯ J.currentDensity c t) x) :=
  curl_differentiable_time _ (currentDensity_ContDiff hJ) x

end LorentzCurrentDensity

end Electromagnetism
