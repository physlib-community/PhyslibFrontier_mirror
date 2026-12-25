/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
public import Physlib.Electromagnetism.Kinematics.ElectricField
public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import Physlib.Electromagnetism.Vacuum.Constant
public import PhyslibFrontier.Electromagnetism.Dynamics.CurrentDensity
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.Basic
/-!

# The first London equation

## i. Overview

The London brothers described the electromagnetic behaviour of a superconductor with two equations
for the supercurrent density `J`. The first is `Λ ∂J/∂t = E`, where `E` is the electric field and
`Λ = m / (n q²)` is the London parameter. The electric field accelerates the carriers freely, with
no friction.

The equation is an assumption of the London model, so we define it as a condition on the
electromagnetic potential and the current density.

The first consequence is zero resistance. An electric field makes the supercurrent change in
time, so a steady supercurrent flows with no electric field to drive it. In an ordinary conductor,
Ohm's law requires an electric field to keep a current flowing.

A material obeying only the first London equation is a perfect conductor. Taking the curl of the
first London equation and using Faraday's law `∇ × E = - ∂B/∂t` gives
`∂/∂t (Λ ∇ × J + B) = 0`. So in a perfect conductor the combination `Λ ∇ × J + B` keeps, at each
point, the value it had at the start. Physically, this means that a field present when the
material became perfectly conducting is not expelled. The second London equation is the
statement that this conserved combination is zero, see the module `SecondLondonEquation`.

## ii. Key results

All are in the namespace `LondonSuperconductor`.

- `FirstLondonEquation` : the first London equation `Λ ∂J/∂t = E`.
- `electricField_eq_zero_of_firstLondonEquation` : a steady supercurrent flows with no electric
  field.
- `time_deriv_londonParameter_smul_curl_currentDensity_add_magneticField_eq_zero` : the first
  London equation gives `∂/∂t (Λ ∇ × J + B) = 0`.
- `londonParameter_smul_curl_currentDensity_add_magneticField_eq` : so `Λ ∇ × J + B` at any time
  equals its value at any other time.
- `firstLondonEquation_constantEB_zero` : a uniform magnetic field with no electric field and no
  current obeys the first London equation.

## iii. Table of contents

- A. The first London equation
- B. Zero resistance
- C. The combination conserved by a perfect conductor
- D. A uniform field frozen into a perfect conductor

## iv. References

* F. London and H. London, The Electromagnetic Equations of the Supraconductor,
  Proc. R. Soc. Lond. A 149 (1935), 71–88, the original paper of the London equations. The
  first London equation `Λ ∂J/∂t = E` is equation (1) in the introduction, p. 71, called there
  the acceleration equation. Its curl is combined with Faraday's law in section 1, p. 72,
  equation (2).
  In the publisher's PDF, p. 71 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=1> and p. 72 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=2>.
  [ref: london_london_1935]
* Wikipedia contributors, London equations, section Description. The first London equation.
  <https://en.wikipedia.org/wiki/London_equations#Description>.
  [ref: wikipedia_london_equations]
* Wikipedia contributors, London equations, section Rationale, subsection Original arguments.
  Ohm's law cannot describe a material with no resistance, and the first London equation instead
  lets the electric field accelerate the carriers freely. The curl of the first London equation is
  combined with Faraday's law, and a perfect conductor is compared with a superconductor.
  <https://en.wikipedia.org/wiki/London_equations#Original_arguments>.
  [ref: wikipedia_london_equations]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604. The London
  equations. [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, p. 603. A superconductor is
  perfectly diamagnetic, not only a perfect conductor. [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 5.15, pp. 208–212. Faraday's law of
  induction. Its differential form `∇ × E + ∂B/∂t = 0` is eq. (5.143) on p. 211.
  [ref: jackson1999classical]

Section C combines the curl of the first London equation with Faraday's law. Jackson gives both
ingredients, but does not write out this short step. The Wikipedia subsection Original arguments
does.

-/

@[expose] public section

namespace Electromagnetism

open Time Space ElectromagneticPotential ContDiff

namespace LondonSuperconductor

variable (S : LondonSuperconductor)

/-!

## A. The first London equation

-/

/-- The first London equation `Λ ∂J/∂t = E`, which says that the electric field accelerates the
supercurrent without friction. Here `J` is the supercurrent density, `E` is the electric field
and `Λ` is the London parameter. It is the first of the two equations of F. and H. London (1935). -/
def FirstLondonEquation (c : SpeedOfLight) (V : ElectromagneticPotential 3)
    (J : LorentzCurrentDensity 3) : Prop :=
  ∀ t x, S.londonParameter • ∂ₜ (fun t => J.currentDensity c t x) t = V.electricField c t x

/-!

## B. Zero resistance

-/

/-- Where the supercurrent density is steady in time, the electric field vanishes, so the
supercurrent flows with no field to drive it. -/
lemma electricField_eq_zero_of_firstLondonEquation {c : SpeedOfLight}
    {V : ElectromagneticPotential 3} {J : LorentzCurrentDensity 3}
    (h : S.FirstLondonEquation c V J) {t : Time} {x : Space}
    (hJ : ∂ₜ (fun t => J.currentDensity c t x) t = 0) :
    V.electricField c t x = 0 := by
  rw [← h t x, hJ, smul_zero]

/-!

## C. The combination conserved by a perfect conductor

The curl of the first London equation is `Λ ∂(∇ × J)/∂t = ∇ × E`. Faraday's law turns the right
side into `- ∂B/∂t`. So `Λ ∇ × J + B` does not change in time. Faraday's law holds for any smooth
electromagnetic potential, so Maxwell's equations with sources are not needed here.

-/

variable {𝓕 : FreeSpace} {V : ElectromagneticPotential 3} {J : LorentzCurrentDensity 3}

/-- In a material obeying the first London equation, Faraday's law gives
`∂/∂t (Λ ∇ × J + B) = 0` at every point. Here `J` is the supercurrent density, `B` is the
magnetic field and `Λ` is the London parameter. The potential and the current are smooth. -/
lemma time_deriv_londonParameter_smul_curl_currentDensity_add_magneticField_eq_zero
    (h : S.FirstLondonEquation 𝓕.c V J) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J)
    (t : Time) (x : Space) :
    ∂ₜ (fun t => S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x +
      V.magneticField 𝓕.c t x) t = 0 := by
  have hJ' : ContDiff ℝ 2 J := hJ.of_le (by simp)
  have hJ2 : ContDiff ℝ 2 ↿(J.currentDensity 𝓕.c) :=
    LorentzCurrentDensity.currentDensity_ContDiff hJ'
  rw [Time.deriv_add (fun t => S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x)
      (fun t => V.magneticField 𝓕.c t x)
      ((J.curl_currentDensity_differentiable_time hJ' x t).fun_const_smul _)
      (V.magneticField_differentiable_time (hV.of_le (by simp)) x t),
    Time.deriv_smul _ _ (J.curl_currentDensity_differentiable_time hJ' x),
    time_deriv_curl_commute _ t x hJ2,
    ← Pi.smul_apply S.londonParameter (∇ ⨯ _) x,
    ← curl_smul _ _ (time_deriv_differentiable_space hJ2 t),
    show S.londonParameter • (fun x => ∂ₜ (fun t => J.currentDensity 𝓕.c t x) t) =
      V.electricField 𝓕.c t from funext fun x => h t x,
    ThreeDimension.faradayLaw V t x hV, neg_add_cancel]

/-- In a material obeying the first London equation, `Λ ∇ × J + B` at each point keeps the same
value at all times. Here `J` is the supercurrent density, `B` is the magnetic field and `Λ` is the
London parameter. The potential and the current are smooth. -/
lemma londonParameter_smul_curl_currentDensity_add_magneticField_eq
    (h : S.FirstLondonEquation 𝓕.c V J) (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J)
    (t t₀ : Time) (x : Space) :
    S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x + V.magneticField 𝓕.c t x =
      S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t₀) x + V.magneticField 𝓕.c t₀ x := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    (((J.curl_currentDensity_differentiable_time (hJ.of_le (by simp)) x).fun_const_smul _).fun_add
      (V.magneticField_differentiable_time (hV.of_le (by simp)) x)) (fun t => ?_) t t₀
  ext r
  rw [_root_.zero_apply, show r = r.val • (1 : Time) by ext; simp, map_smul, ← Time.deriv_eq,
    S.time_deriv_londonParameter_smul_curl_currentDensity_add_magneticField_eq_zero h hV hJ t x,
    smul_zero]

/-!

## D. A uniform field frozen into a perfect conductor

A perfect conductor that becomes perfectly conducting while a uniform magnetic field is applied
keeps that field, with no electric field and no current. Such a state obeys the first London
equation. In Physlib the uniform field is the potential `constantEB` with no electric field,
which solves Maxwell's equations with zero current. The module `SecondLondonEquation` shows that
this state does not obey the second London equation.

-/

/-- A uniform magnetic field with no electric field and no current obeys the first London equation.
Here the field is given by a constant antisymmetric field matrix `B₀`. -/
lemma firstLondonEquation_constantEB_zero {c : SpeedOfLight} {B₀ : Fin 3 × Fin 3 → ℝ}
    {B₀_antisymm : ∀ i j, B₀ (i, j) = - B₀ (j, i)} :
    S.FirstLondonEquation c (constantEB c 0 B₀ B₀_antisymm) 0 := by
  intro t x
  simp

end LondonSuperconductor

end Electromagnetism
