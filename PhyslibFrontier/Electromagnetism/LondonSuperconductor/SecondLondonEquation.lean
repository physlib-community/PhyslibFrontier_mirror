/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.FirstLondonEquation
/-!

# The second London equation

## i. Overview

The London brothers described the electromagnetic behaviour of a superconductor with two equations
for the supercurrent density `J`. The second is `Λ ∇ × J = - B`, where `B` is the magnetic field
and `Λ = m / (n q²)` is the London parameter. A magnetic field in the superconductor comes with a
circulating supercurrent. This leads to the Meissner effect, which is shown in the module
`MeissnerEffect`.

The equation is an assumption of the London model, so we define it as a condition on the
electromagnetic potential and the current density.

The first London equation alone keeps `Λ ∇ × J + B` constant in time, see the module
`FirstLondonEquation`. The second London equation says that this constant is zero. So, given the
first equation, the second holds at all times as soon as it holds at one time. It is a condition
on the state of the superconductor, which the dynamics then preserves. This is how the London
brothers arrived at it: of all the states a perfect conductor allows, a superconductor is in the
one where the conserved combination `Λ ∇ × J + B` is zero.

## ii. Key results

- `LondonSuperconductor.SecondLondonEquation` : the second London equation `Λ ∇ × J = - B`.
- `LondonSuperconductor.secondLondonEquation_iff_of_firstLondonEquation` : given the first London
  equation, the second holds at all times if and only if it holds at one time.

## iii. Table of contents

- A. The second London equation
- B. The second London equation is preserved in time

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604. The London
  equations. [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, p. 603. A superconductor is
  perfectly diamagnetic, not only a perfect conductor. [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 5.15, pp. 208–212. Faraday's law of
  induction. Its differential form `∇ × E + ∂B/∂t = 0` is eq. (5.143) on p. 211.
  [ref: jackson1999classical]

Section B uses the conservation of `Λ ∇ × J + B` from the module `FirstLondonEquation`. That
conservation combines the curl of the first London equation with Faraday's law. Jackson gives
both ingredients, but does not write out this short step.

-/

@[expose] public section

namespace Electromagnetism

open Time Space ElectromagneticPotential ContDiff

namespace LondonSuperconductor

variable (S : LondonSuperconductor)

/-!

## A. The second London equation

-/

/-- The second London equation `Λ ∇ × J = - B`, relating the curl of the supercurrent to the
magnetic field. Here `J` is the supercurrent density, `B` is the magnetic field and `Λ` is the
London parameter. -/
def SecondLondonEquation (c : SpeedOfLight) (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) : Prop :=
  ∀ t, S.londonParameter • ∇ ⨯ (J.currentDensity c t) = - V.magneticField c t

/-!

## B. The second London equation is preserved in time

-/

variable {𝓕 : FreeSpace} {V : ElectromagneticPotential 3} {J : LorentzCurrentDensity 3}

/-- Given the first London equation, the second London equation `Λ ∇ × J = - B` holds at all
times if and only if it holds at one time `t₀`. Here `J` is the supercurrent density, `B` is the
magnetic field and `Λ` is the London parameter. The potential and the current are smooth. -/
lemma secondLondonEquation_iff_of_firstLondonEquation (h : S.FirstLondonEquation 𝓕.c V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (t₀ : Time) :
    S.SecondLondonEquation 𝓕.c V J ↔
      S.londonParameter • ∇ ⨯ J.currentDensity 𝓕.c t₀ = - V.magneticField 𝓕.c t₀ := by
  refine ⟨fun h₂ => h₂ t₀, fun h₀ t => funext fun x => ?_⟩
  have h₀x := congrFun h₀ x
  simp only [Pi.smul_apply, Pi.neg_apply] at h₀x ⊢
  rw [← add_eq_zero_iff_eq_neg] at h₀x ⊢
  rw [S.londonParameter_smul_curl_currentDensity_add_magneticField_eq h hV hJ t t₀ x, h₀x]

end LondonSuperconductor

end Electromagnetism
