/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.PenetrationDepth
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.SecondLondonEquation
/-!

# The Meissner effect in a London superconductor

## i. Overview

A superconductor expels a magnetic field from its bulk. This is the Meissner effect. In the
London model it follows from the second London equation `Λ ∇ × J = - B` and Maxwell's equations,
where `J` is the supercurrent density and `Λ` is the London parameter.

When the electric field is static, Ampère's law gives `∇ × B = μ₀ J`. Together with the second
London equation and `∇ ⬝ B = 0` this gives the screening equation `Δᵥ B = (1 / λ²) B`. Here
`Δᵥ` is the vector Laplacian and `λ = √(Λ / μ₀)` is the London penetration depth.

It follows that a superconductor filling all of space cannot hold a nonzero uniform magnetic
field. A perfect conductor obeys only the first London equation, so it could keep any static
field frozen in.

The decay of a field below the flat surface of a superconductor is treated in the module
`IsHalfSpaceSolution`.

We take the current density in Maxwell's equations to be the supercurrent alone. This is exact
at zero temperature, where there are no normal electrons. It also holds when the supercurrent
is steady. The first London equation then gives `E = 0`, so no normal current flows.

## ii. Key results

- `LondonSuperconductor.curl_curl_magneticField_eq` : for a static electric field,
  `∇ × (∇ × B) = - (μ₀ / Λ) B`.
- `LondonSuperconductor.laplacianVec_magneticField_eq` : the screening equation
  `Δᵥ B = (1 / λ²) B` for a static electric field.
- `LondonSuperconductor.magneticField_eq_zero_of_uniform` : the Meissner effect for uniform
  fields. A uniform magnetic field inside the superconductor is zero.

## iii. Table of contents

- A. The curl of the curl of the magnetic field
- B. The screening equation
- C. Uniform fields are expelled

## iv. References

* W. Meissner and R. Ochsenfeld, Ein neuer Effekt bei Eintritt der Supraleitfähigkeit,
  Naturwissenschaften 21 (1933), 787–788. The two-page note reporting the discovery of the
  effect. https://doi.org/10.1007/BF01504252 [ref: meissner_ochsenfeld_1933]
* A. M. Forrest, Meissner and Ochsenfeld revisited, Eur. J. Phys. 4 (1983), 117–120. An English
  translation of the note of Meissner and Ochsenfeld, with a commentary.
  https://doi.org/10.1088/0143-0807/4/2/011 [ref: forrest_1983]
* F. London and H. London, The Electromagnetic Equations of the Supraconductor,
  Proc. R. Soc. Lond. A 149 (1935), 71–88, section 1, pp. 72–73. Equation (3) on p. 72 is the
  screening equation for the time derivative `∂B/∂t`. Equation (4) on p. 72 is its integral over
  time. It holds for the field minus the field at the initial time. Equation (5) on p. 72 is the
  screening equation `Δᵥ B = (1 / λ²) B` for the field itself, in the units of the paper.
  Equation (6) on p. 73 is the second London equation, which is said there to include the Meissner
  effect.
  In the publisher's PDF, p. 72 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=2> and p. 73 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=3>.
  [ref: london_london_1935]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations, the penetration depth and the Meissner effect). [ref: jackson1999classical]
* Wikipedia contributors, London equations, section London penetration depth. The screening
  equation `Δᵥ B = (1 / λ²) B`.
  <https://en.wikipedia.org/wiki/London_equations#London_penetration_depth>.
  [ref: wikipedia_london_equations]
* Wikipedia contributors, Meissner effect, section Distinction from perfect conductivity. A
  perfect conductor keeps a magnetic field frozen in. A superconductor expels it.
  <https://en.wikipedia.org/wiki/Meissner_effect#Distinction_from_perfect_conductivity>.
  [ref: wikipedia_meissner_effect]

-/

@[expose] public section

namespace Electromagnetism

open Time Space ElectromagneticPotential ThreeDimension ContDiff

namespace LondonSuperconductor

variable (S : LondonSuperconductor)
variable {𝓕 : FreeSpace} {V : ElectromagneticPotential 3} {J : LorentzCurrentDensity 3}

/-!

## A. The curl of the curl of the magnetic field

We take the electromagnetic potential to obey Maxwell's equations in free space, with the
supercurrent as their source. The electric field is static. We first assume the second London
equation only at one point, so that the result also applies to a sample that fills only part of
space.

-/

/-- In a static electric field, Ampère's law gives `∇ × (∇ × B) = - (μ₀ / Λ) B` at any point where
the second London equation holds. Here `B` is the magnetic field, `Λ` is the London parameter and
`μ₀` is the permeability of free space. -/
lemma curl_curl_magneticField_apply_eq (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (t : Time) (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (x : Space)
    (hL : S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x) :
    (∇ ⨯ (∇ ⨯ V.magneticField 𝓕.c t)) x =
      - (𝓕.μ₀ / S.londonParameter) • V.magneticField 𝓕.c t x := by
  have hcurl : ∇ ⨯ V.magneticField 𝓕.c t = 𝓕.μ₀ • J.currentDensity 𝓕.c t := by
    funext y
    rw [ampereLaw V J t y h hV hJ, hE y, smul_zero, smul_zero, add_zero, Pi.smul_apply]
  rw [hcurl, curl_smul _ _ (LorentzCurrentDensity.currentDensity_differentiable_space
      (hJ.differentiable (by simp)) t), Pi.smul_apply]
  have hJc : (∇ ⨯ J.currentDensity 𝓕.c t) x =
      S.londonParameter⁻¹ • (- V.magneticField 𝓕.c t x) := by
    rw [← hL, smul_smul, inv_mul_cancel₀ S.londonParameter_ne_zero, one_smul]
  rw [hJc, smul_smul, smul_neg, ← neg_smul, div_eq_mul_inv]

/-- In a static electric field, Ampère's law and the second London equation give the curl of
the curl of the magnetic field, `∇ × (∇ × B) = - (μ₀ / Λ) B`. Here `B` is the magnetic field,
`Λ` is the London parameter and `μ₀` is the permeability of free space. -/
lemma curl_curl_magneticField_eq (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (hL : S.SecondLondonEquation 𝓕.c V J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0) :
    ∇ ⨯ (∇ ⨯ V.magneticField 𝓕.c t) = - (𝓕.μ₀ / S.londonParameter) • V.magneticField 𝓕.c t := by
  funext x
  rw [S.curl_curl_magneticField_apply_eq h hV hJ t hE x (by simpa using congrFun (hL t) x),
    Pi.smul_apply]

/-!

## B. The screening equation

-/

/-- The London screening equation `Δᵥ B = (1 / λ²) B` for a static electric field, at any point
where the second London equation holds. Here `B` is the magnetic field, `Δᵥ` is the vector
Laplacian and `λ` is the penetration depth. -/
lemma laplacianVec_magneticField_apply_eq (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (t : Time) (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (x : Space)
    (hL : S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x) :
    Δᵥ (V.magneticField 𝓕.c t) x =
      (1 / S.penetrationDepth 𝓕 ^ 2) • V.magneticField 𝓕.c t x := by
  have hB : ContDiff ℝ 2 (V.magneticField 𝓕.c t) :=
    V.magneticField_space_contDiff (n := 2) (hV.of_le (by simp)) t
  have hcc := congrFun (curl_of_curl _ hB) x
  have hdiv : ∇ ⬝ V.magneticField 𝓕.c t = 0 := funext fun x => gaussLawMagnetic V t x hV
  rw [S.curl_curl_magneticField_apply_eq h hV hJ t hE x hL, hdiv, grad_zero, zero_sub,
    Pi.neg_apply] at hcc
  rw [← neg_neg (Δᵥ _ x), ← hcc, neg_smul, neg_neg, penetrationDepth_sq, one_div_div]

/-- The London screening equation `Δᵥ B = (1 / λ²) B` for a static electric field, in a
superconductor filling all of space. Here `B` is the magnetic field, `Δᵥ` is the vector Laplacian
and `λ` is the penetration depth. -/
lemma laplacianVec_magneticField_eq (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (hL : S.SecondLondonEquation 𝓕.c V J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0) :
    Δᵥ (V.magneticField 𝓕.c t) =
      (1 / S.penetrationDepth 𝓕 ^ 2) • V.magneticField 𝓕.c t := by
  funext x
  rw [S.laplacianVec_magneticField_apply_eq h hV hJ t hE x (by simpa using congrFun (hL t) x),
    Pi.smul_apply]

/-!

## C. Uniform fields are expelled

-/

/-- The Meissner effect for uniform fields. In a superconductor filling all of space, with a
static electric field, a magnetic field that is the same at every point of space is zero. -/
lemma magneticField_eq_zero_of_uniform (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (hL : S.SecondLondonEquation 𝓕.c V J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    {B₀ : EuclideanSpace ℝ (Fin 3)} (hB : ∀ x, V.magneticField 𝓕.c t x = B₀) :
    B₀ = 0 := by
  have hcc := S.curl_curl_magneticField_eq h hV hJ hL t hE
  have hconst : V.magneticField 𝓕.c t = fun _ => B₀ := funext hB
  rw [hconst, curl_const, curl_zero] at hcc
  have hcoef : 𝓕.μ₀ / S.londonParameter ≠ 0 := div_ne_zero 𝓕.μ₀_ne_zero S.londonParameter_ne_zero
  have := congrFun hcc 0
  simpa [hcoef] using this.symm

end LondonSuperconductor

end Electromagnetism
