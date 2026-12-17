/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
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

We also show that a superconductor cannot hold a nonzero uniform magnetic field. A perfect
conductor obeys only the first London equation, so it could keep any static field frozen in.

We take the current density in Maxwell's equations to be the supercurrent alone. This is exact
at zero temperature, where there are no normal electrons. It also holds when the supercurrent
is steady. The first London equation then gives `E = 0`, so no normal current flows.

Physlib's Maxwell equations (`IsExtrema`) hold on all of space. The results here therefore
describe a superconductor that fills all of space. The surface of a sample and the field outside
it are not modelled. In particular, we do not prove the decay `B₀ e^{-x/λ}` of a field with the
depth `x` below a flat surface.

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

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations, the penetration depth and the Meissner effect). [ref: jackson1999classical]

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
supercurrent as their source. The electric field is static.

-/

/-- In a static electric field, Ampère's law and the second London equation give the curl of
the curl of the magnetic field, `∇ × (∇ × B) = - (μ₀ / Λ) B`. Here `B` is the magnetic field,
`Λ` is the London parameter and `μ₀` is the permeability of free space. -/
lemma curl_curl_magneticField_eq (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (hL : S.SecondLondonEquation 𝓕.c V J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0) :
    ∇ ⨯ (∇ ⨯ V.magneticField 𝓕.c t) = - (𝓕.μ₀ / S.londonParameter) • V.magneticField 𝓕.c t := by
  have hcurl : ∇ ⨯ V.magneticField 𝓕.c t = 𝓕.μ₀ • J.currentDensity 𝓕.c t := by
    funext x
    rw [ampereLaw V J t x h hV hJ, hE x, smul_zero, smul_zero, add_zero, Pi.smul_apply]
  rw [hcurl, curl_smul _ _ (LorentzCurrentDensity.currentDensity_differentiable_space
      (hJ.differentiable (by simp)) t)]
  have hJc : ∇ ⨯ J.currentDensity 𝓕.c t =
      S.londonParameter⁻¹ • (- V.magneticField 𝓕.c t) := by
    rw [← hL t, smul_smul, inv_mul_cancel₀ S.londonParameter_ne_zero, one_smul]
  rw [hJc, smul_smul, smul_neg, ← neg_smul, div_eq_mul_inv]

/-!

## B. The screening equation

-/

/-- The London screening equation `Δᵥ B = (1 / λ²) B` for a static electric field, in a
superconductor filling all of space. Here `B` is the magnetic field, `Δᵥ` is the vector Laplacian
and `λ` is the penetration depth. For a sample with a flat surface and a field parallel to it, the
bounded solution is `B₀ e^{-x/λ}`, where `x` is the depth and `B₀` is the field at the surface.
This decay is not proved here. -/
lemma laplacianVec_magneticField_eq (h : IsExtrema 𝓕 V J) (hV : ContDiff ℝ ∞ V)
    (hJ : ContDiff ℝ ∞ J) (hL : S.SecondLondonEquation 𝓕.c V J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0) :
    Δᵥ (V.magneticField 𝓕.c t) =
      (1 / S.penetrationDepth 𝓕 ^ 2) • V.magneticField 𝓕.c t := by
  have hB : ContDiff ℝ 2 (V.magneticField 𝓕.c t) := by
    rw [magneticField_eq_magneticFieldMatrix V (hV.differentiable (by simp))]
    refine contDiff_euclidean.mpr fun i => ?_
    exact (magneticFieldMatrix_space_contDiff V (hV.of_le (by simp)) t _).neg
  have hcc := curl_of_curl _ hB
  have hdiv : ∇ ⬝ V.magneticField 𝓕.c t = 0 := funext fun x => gaussLawMagnetic V t x hV
  rw [S.curl_curl_magneticField_eq h hV hJ hL t hE, hdiv, grad_zero, zero_sub] at hcc
  rw [← neg_neg (Δᵥ _), ← hcc, neg_smul, neg_neg, penetrationDepth_sq, one_div_div]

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
