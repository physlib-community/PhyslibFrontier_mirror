/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.ThreeDimension.MaxwellEquations
public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.PenetrationDepth
public import PhyslibFrontier.Mathematics.ForMathlib.ODE.ExponentialSolutions
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.SecondLondonEquation
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Laplacian
/-!

# The Meissner effect in a London superconductor

## i. Overview

A superconductor expels a magnetic field from its bulk. This is the Meissner effect. In the
London model it follows from the second London equation `Λ ∇ × J = - B` and Maxwell's equations,
where `J` is the supercurrent density and `Λ` is the London parameter.

When the electric field is static, Ampère's law gives `∇ × B = μ₀ J`. Together with the second
London equation and `∇ ⬝ B = 0` this gives the screening equation `Δᵥ B = (1 / λ²) B`. Here
`Δᵥ` is the vector Laplacian and `λ = √(Λ / μ₀)` is the London penetration depth.

We first show that a superconductor filling all of space cannot hold a nonzero uniform magnetic
field. A perfect conductor obeys only the first London equation, so it could keep any static
field frozen in.

We then treat a sample filling the half-space `x₀ ≥ 0`, with the flat surface `x₀ = 0`, so that
`x₀` is the depth below the surface. Take a magnetic field `B(x) = b(x₀)` that depends only on
the depth and stays bounded inside the sample. It decays as `e^{-x₀/λ} b(0)`, where `b(0)` is the
field at the surface. So the field only reaches a distance of about `λ` into the sample.

We take the current density in Maxwell's equations to be the supercurrent alone. This is exact
at zero temperature, where there are no normal electrons. It also holds when the supercurrent
is steady. The first London equation then gives `E = 0`, so no normal current flows.

Physlib's Maxwell equations (`IsExtrema`) hold on all of space, with a smooth potential and
current. For the half-space, Maxwell's equations hold everywhere, but the second London equation
is assumed only inside the sample. The field is assumed to depend only on `x₀` everywhere, and
the region outside may hold any smooth current consistent with this. A sample in
vacuum is not covered: there the supercurrent jumps to zero at the surface, so it is not smooth.

## ii. Key results

- `LondonSuperconductor.curl_curl_magneticField_eq` : for a static electric field,
  `∇ × (∇ × B) = - (μ₀ / Λ) B`.
- `LondonSuperconductor.laplacianVec_magneticField_eq` : the screening equation
  `Δᵥ B = (1 / λ²) B` for a static electric field.
- `LondonSuperconductor.magneticField_eq_zero_of_uniform` : the Meissner effect for uniform
  fields. A uniform magnetic field inside the superconductor is zero.
- `LondonSuperconductor.magneticField_eq_exp_neg_div_penetrationDepth_smul_of_bounded` : below a
  flat surface, a bounded magnetic field `B(x) = b(x₀)` that depends only on the depth `x₀` is
  `e^{-x₀/λ} b(0)`.

## iii. Table of contents

- A. The curl of the curl of the magnetic field
- B. The screening equation
- C. Uniform fields are expelled
- D. Decay of the field below a flat surface

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations, the penetration depth, the Meissner effect and the decay of the field into a
  superconductor). [ref: jackson1999classical]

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

/-- In a static electric field, Ampère's law gives the curl of the curl of the magnetic field at
any point where the second London equation holds: `∇ × (∇ × B) = - (μ₀ / Λ) B`. Here `B` is the
magnetic field, `Λ` is the London parameter and `μ₀` is the permeability of free space. -/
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

/-!

## D. Decay of the field below a flat surface

The sample fills the half-space `x₀ ≥ 0`, so that the coordinate `x₀` is the depth below its
surface. For a field that depends only on the depth, the screening equation becomes the ordinary
differential equation `b'' = b / λ²` in the depth. Its solutions are combinations of `e^{-x₀/λ}`
and `e^{x₀/λ}`. The second grows without bound into the sample, so a bounded field decays. The
mathematical step is `Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded`.

-/

/-- The Meissner effect below a flat surface. The sample fills the half-space `x₀ ≥ 0`, where
the second London equation holds, and the electric field is static. A magnetic field that depends
only on the depth, `B(x) = b(x₀)`, and is bounded in the sample decays as `B(x) = e^{-x₀/λ} b(0)`.
Here `b(0)` is the field at the surface and `λ` is the penetration depth. -/
lemma magneticField_eq_exp_neg_div_penetrationDepth_smul_of_bounded (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (hL : ∀ x : Space, 0 ≤ x 0 →
      S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, V.magneticField 𝓕.c t x = b (x 0))
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (x : Space) (hx : 0 ≤ x 0) :
    V.magneticField 𝓕.c t x = Real.exp (-x 0 / S.penetrationDepth 𝓕) • b 0 := by
  have hpt : ∀ s : ℝ, (s • Space.basis 0 : Space) 0 = s := fun s => by simp
  have hbC : ContDiff ℝ 2 b := by
    have hbB : b = fun s => V.magneticField 𝓕.c t (s • Space.basis 0) :=
      funext fun s => by rw [hb, hpt]
    rw [hbB]
    exact (V.magneticField_space_contDiff (n := 2) (hV.of_le (by simp)) t).comp
      (contDiff_id.smul contDiff_const)
  obtain ⟨C, hC⟩ := hbdd
  rw [hb x]
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul]
  have hbi : ContDiff ℝ 2 (fun s => b s i) := contDiff_euclidean.mp hbC i
  have hl := S.penetrationDepth_pos 𝓕
  rw [show -x 0 / S.penetrationDepth 𝓕 = -(S.penetrationDepth 𝓕)⁻¹ * x 0 by ring]
  refine Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded (inv_pos.mpr hl) hbi
    (fun s hs => ?_) ⟨C, fun s hs => ?_⟩ hx
  · have hs' : 0 ≤ (s • Space.basis 0 : Space) 0 := by rw [hpt]; exact hs
    have := congrArg (· i)
      (S.laplacianVec_magneticField_apply_eq h hV hJ t hE _ (hL _ hs'))
    have hfun : (fun y : Space => V.magneticField 𝓕.c t y i) = fun y => (fun s => b s i) (y 0) :=
      funext fun y => by rw [hb]
    simp only [laplacianVec_apply, PiLp.smul_apply, smul_eq_mul] at this
    rw [hfun, laplacian_comp_eval hbi, hpt, hb, hpt] at this
    rw [this, inv_pow, one_div]
  · calc |b s i| ≤ ‖b s‖ := PiLp.norm_apply_le (b s) i
      _ = ‖V.magneticField 𝓕.c t (s • Space.basis 0)‖ := by rw [hb, hpt]
      _ ≤ C := hC _ (by rw [hpt]; exact hs)

end LondonSuperconductor

end Electromagnetism
