/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Dynamics.CurrentDensity
public import Physlib.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.FirstLondonEquation
public import PhyslibFrontier.Electromagnetism.Vacuum.Constant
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
one where the conserved combination `Λ ∇ × J + B` is zero. Other states are allowed by the first
equation: a uniform magnetic field frozen into a perfect conductor obeys the first London
equation but not the second.

## ii. Key results

- `LondonSuperconductor.SecondLondonEquation` : the second London equation `Λ ∇ × J = - B`.
- `LondonSuperconductor.secondLondonEquation_iff_of_firstLondonEquation` : given the first London
  equation, the second holds at all times if and only if it holds at one time.
- `LondonSuperconductor.exists_firstLondonEquation_not_secondLondonEquation` : the first London
  equation does not imply the second, even for fields solving Maxwell's equations. A perfect
  conductor can hold a frozen uniform magnetic field.

## iii. Table of contents

- A. The second London equation
- B. The second London equation is preserved in time
- C. A perfect conductor can hold a frozen uniform field

## iv. References

* F. London and H. London, The Electromagnetic Equations of the Supraconductor,
  Proc. R. Soc. Lond. A 149 (1935), 71–88, the original paper of the London equations. In
  section 1, p. 72, equations (2) to (4) follow from the first London equation alone, and allow
  a magnetic field to stay frozen in. The second London equation `Λ ∇ × J = - B` is equation (6)
  of section 1, p. 73, in the units of the paper. It is postulated there as the fundamental
  equation, and is said to include the Meissner effect.
  In the publisher's PDF, p. 72 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=2> and p. 73 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=3>.
  [ref: london_london_1935]
* Wikipedia contributors, London equations, section Description. The second London equation.
  <https://en.wikipedia.org/wiki/London_equations#Description>.
  [ref: wikipedia_london_equations]
* Wikipedia contributors, London equations, section Rationale, subsection Original arguments.
  The first London equation and Faraday's law keep `Λ ∇ × J + B` constant in time. The London
  brothers set this constant to zero, because of the Meissner effect. A perfect conductor can
  instead keep a magnetic field.
  <https://en.wikipedia.org/wiki/London_equations#Original_arguments>.
  [ref: wikipedia_london_equations]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604. The London
  equations. [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, p. 603. A superconductor is
  perfectly diamagnetic, not only a perfect conductor. [ref: jackson1999classical]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 5.15, pp. 208–212. Faraday's law of
  induction. Its differential form `∇ × E + ∂B/∂t = 0` is eq. (5.143) on p. 211.
  [ref: jackson1999classical]

Section B uses the conservation of `Λ ∇ × J + B` from the module `FirstLondonEquation`. That
conservation combines the curl of the first London equation with Faraday's law. Jackson gives
both ingredients, but does not write out this short step. The Wikipedia subsection Original
arguments does.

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
London parameter. It is the second of the two equations of F. and H. London (1935). -/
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

/-!

## C. A perfect conductor can hold a frozen uniform field

Take a uniform magnetic field, no electric field and no current, in a material filling all of
space. This is Physlib's potential `constantEB` with `E₀ = 0`, which solves Maxwell's equations in
free space with zero current. In Physlib the uniform field is given by an antisymmetric matrix
`B₀`, and the field vector has components `Bᵢ = - B₀ (i + 1, i + 2)`. Physically, this is a
perfect conductor that became perfectly conducting while the field was applied. The field stays
frozen in it.

The first London equation holds, since there is neither an electric field nor a current, see
`firstLondonEquation_constantEB_zero` in the module `FirstLondonEquation`. The second fails,
since `∇ × J = 0` but `B ≠ 0`. So the first London equation does not imply the second, even
together with Maxwell's equations. Zero resistance alone does not expel a magnetic field: the
Meissner effect is an extra property of a superconductor. Compare
`magneticField_eq_zero_of_uniform` in the module `MeissnerEffect`, by which a superconductor cannot
hold a nonzero uniform field.

-/

/-- A nonzero uniform magnetic field with no current does not obey the second London equation.
Here the field is given by a nonzero constant antisymmetric field matrix `B₀`. -/
lemma not_secondLondonEquation_constantEB_zero {c : SpeedOfLight} {B₀ : Fin 3 × Fin 3 → ℝ}
    {B₀_antisymm : ∀ i j, B₀ (i, j) = - B₀ (j, i)} (hB₀ : B₀ ≠ 0) :
    ¬ S.SecondLondonEquation c (constantEB c 0 B₀ B₀_antisymm) 0 := by
  intro h
  have hB := congrFun (h 0) 0
  simp only [LorentzCurrentDensity.currentDensity_zero, Pi.zero_apply, Pi.smul_apply,
    Pi.neg_apply] at hB
  apply constantEB_magneticField_ne_zero (c := c) (E₀ := 0) (B₀_antisymm := B₀_antisymm) hB₀ 0 0
  rw [← neg_eq_zero, ← hB, curl_zero, Pi.zero_apply, smul_zero]

/-- The first London equation does not imply the second, even for smooth fields that solve
Maxwell's equations in free space. A uniform magnetic field with no electric field and no current
is such a state: a perfect conductor holding a frozen field, which a superconductor would expel. -/
lemma exists_firstLondonEquation_not_secondLondonEquation (𝓕 : FreeSpace) :
    ∃ (V : ElectromagneticPotential 3) (J : LorentzCurrentDensity 3), ContDiff ℝ ∞ V ∧
      ContDiff ℝ ∞ J ∧ IsExtrema 𝓕 V J ∧ S.FirstLondonEquation 𝓕.c V J ∧
      ¬ S.SecondLondonEquation 𝓕.c V J := by
  let B₀ : Fin 3 × Fin 3 → ℝ := fun ij => if ij = (0, 1) then 1 else if ij = (1, 0) then -1 else 0
  have B₀_antisymm : ∀ i j, B₀ (i, j) = - B₀ (j, i) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [B₀]
  have hB₀ : B₀ ≠ 0 := fun h => by simpa [B₀] using congrFun h (0, 1)
  exact ⟨constantEB 𝓕.c 0 B₀ B₀_antisymm, 0, constantEB_smooth, contDiff_zero_fun,
    constantEB_isExtrema, S.firstLondonEquation_constantEB_zero,
    S.not_secondLondonEquation_constantEB_zero hB₀⟩

end LondonSuperconductor

end Electromagnetism
