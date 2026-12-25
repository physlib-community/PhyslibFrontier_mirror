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
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Div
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
field at the surface. So the field only reaches a distance of about `λ` into the sample. The
field is parallel to the surface. It is screened by a supercurrent that also flows parallel to the
surface, at right angles to the field, and decays as `e^{-x₀/λ}`. Added up over all depths, this
current is `(0, b₂(0), -b₁(0)) / μ₀` per unit length of surface, whatever the penetration depth.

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
- `LondonSuperconductor.magneticField_component_zero_eq_zero` : below a flat surface, a field
  `B(x) = b(x₀)` has no component normal to the surface, inside or outside the sample.
- `LondonSuperconductor.currentDensity_eq_exp_neg_div_penetrationDepth_smul_of_bounded` : the
  screening supercurrent below a flat surface, `J(x) = e^{-x₀/λ} / (μ₀ λ) (0, b₂(0), -b₁(0))`.
- `LondonSuperconductor.norm_currentDensity_eq_exp_neg_div_penetrationDepth_mul_of_bounded` : its
  size, `|J(x)| = e^{-x₀/λ} / (μ₀ λ) |b(0)|`.
- `LondonSuperconductor.integral_currentDensity_Ioi_eq_of_bounded` : the total screening current
  per unit length of surface, `∫₀^∞ J(y + s ê₀) ds = (0, b₂(0), -b₁(0)) / μ₀` for `y` on the
  surface, where `ê₀` is the unit normal pointing into the sample.

## iii. Table of contents

- A. The curl of the curl of the magnetic field
- B. The screening equation
- C. Uniform fields are expelled
- D. Decay of the field below a flat surface
- E. The screening supercurrent below a flat surface
- F. The total screening current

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
  screening equation `Δᵥ B = (1 / λ²) B` for the field itself, in the units of the paper. Its
  solutions decrease exponentially away from the surface. Equation (6) on p. 73 is the second
  London equation, which is said there to include the Meissner effect.
  In the publisher's PDF, p. 72 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=2> and p. 73 is
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=3>.
  [ref: london_london_1935]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the London
  equations, the penetration depth, the Meissner effect and the decay of the field into a
  superconductor). [ref: jackson1999classical]
* Wikipedia contributors, London equations, section London penetration depth. The screening
  equation `Δᵥ B = (1 / λ²) B`. A field parallel to a flat surface decays as `e^{-x₀/λ}`, where
  `x₀` is the depth.
  <https://en.wikipedia.org/wiki/London_equations#London_penetration_depth>.
  [ref: wikipedia_london_equations]
* Wikipedia contributors, Meissner effect, section Explanation. Currents near the surface
  shield the bulk from the applied field. Within the penetration depth of the surface, the
  field is not fully cancelled.
  <https://en.wikipedia.org/wiki/Meissner_effect#Explanation>. [ref: wikipedia_meissner_effect]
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
  have hbC : ContDiff ℝ 2 b :=
    V.contDiff_of_magneticField_eq_comp_eval (n := 2) (hV.of_le (by simp)) t hb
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
    rw [hfun, laplacian_comp_eval fun s => b s i, hpt, hb, hpt] at this
    rw [this, inv_pow, one_div]
  · calc |b s i| ≤ ‖b s‖ := PiLp.norm_apply_le (b s) i
      _ = ‖V.magneticField 𝓕.c t (s • Space.basis 0)‖ := by rw [hb, hpt]
      _ ≤ C := hC _ (by rw [hpt]; exact hs)

/-!

## E. The screening supercurrent below a flat surface

We keep the setting of section D. For a field `B(x) = b(x₀)` that depends only on the depth, the
curl is `∇ × B = (0, -b₂', b₁')`. Ampère's law `∇ × B = μ₀ J` then says that the supercurrent
also depends only on the depth, so its curl has no component along the normal. The second London
equation `Λ ∇ × J = - B` therefore forces the normal component `B₀` to vanish inside the sample.
Gauss's law `∇ ⬝ B = b₀' = 0` makes `B₀` the same at every depth, so it vanishes outside too.
Ampère's law, with the decay of the field, then gives the supercurrent that screens the field. It
flows parallel to the surface, at right angles to the field, and decays with depth over the
penetration depth, as the field does.

-/

/-- Below a flat surface, a magnetic field that depends only on the depth, `B(x) = b(x₀)`, is
parallel to the surface. Its component `B₀` along the normal vanishes, inside the sample and
outside it. The electric field is static, and the second London equation holds in the sample
`x₀ ≥ 0`. Inside the sample this comes from the second London equation. Gauss's law
`∇ ⬝ B = 0` then makes `B₀` the same at every depth, so it also vanishes outside. -/
lemma magneticField_component_zero_eq_zero (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (hL : ∀ x : Space, 0 ≤ x 0 →
      S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, V.magneticField 𝓕.c t x = b (x 0))
    (x : Space) :
    V.magneticField 𝓕.c t x 0 = 0 := by
  have hbC : ContDiff ℝ 2 b :=
    V.contDiff_of_magneticField_eq_comp_eval (n := 2) (hV.of_le (by simp)) t hb
  have hbB : V.magneticField 𝓕.c t = fun y => b (y 0) := funext hb
  have hconst : ∀ s, b s 0 = b 0 0 := by
    refine fun s => is_const_of_deriv_eq_zero
      ((contDiff_euclidean.mp hbC 0).differentiable (by simp)) (fun s => ?_) s 0
    have hdiv := gaussLawMagnetic (𝓕 := 𝓕) V t (s • Space.basis 0) hV
    rw [hbB, div_comp_eval b] at hdiv
    simpa using hdiv
  have hcc := congrArg (· 0) (S.curl_curl_magneticField_apply_eq h hV hJ t hE 0 (hL 0 (by simp)))
  rw [hbB, funext (curl_comp_eval_zero b), curl_comp_eval_zero fun s => WithLp.toLp 2
    ![0, -_root_.deriv (fun s => b s 2) s, _root_.deriv (fun s => b s 1) s]] at hcc
  have hcoef : 𝓕.μ₀ / S.londonParameter ≠ 0 := div_ne_zero 𝓕.μ₀_ne_zero S.londonParameter_ne_zero
  rw [hb, hconst]
  simpa [hcoef, hb] using hcc.symm

/-- The screening supercurrent below a flat surface. The sample fills the half-space `x₀ ≥ 0`,
where the second London equation holds, and the electric field is static. The magnetic field
depends only on the depth, `B(x) = b(x₀)`, and is bounded in the sample. Then the supercurrent
inside the sample is `J(x) = e^{-x₀/λ} / (μ₀ λ) (0, b₂(0), -b₁(0))`. Here `b(0)` is the magnetic
field at the surface, `λ` is the penetration depth and `μ₀` is the permeability of free space.
The current flows parallel to the surface, at right angles to the field, and decays over the
penetration depth. -/
lemma currentDensity_eq_exp_neg_div_penetrationDepth_smul_of_bounded (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (hL : ∀ x : Space, 0 ≤ x 0 →
      S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, V.magneticField 𝓕.c t x = b (x 0))
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (x : Space) (hx : 0 ≤ x 0) :
    J.currentDensity 𝓕.c t x =
      (Real.exp (-x 0 / S.penetrationDepth 𝓕) / (𝓕.μ₀ * S.penetrationDepth 𝓕)) •
        WithLp.toLp 2 ![0, b 0 2, -b 0 1] := by
  have hl := S.penetrationDepth_pos 𝓕
  have hbC : ContDiff ℝ 1 b :=
    V.contDiff_of_magneticField_eq_comp_eval (n := 1) (hV.of_le (by simp)) t hb
  have hdec : ∀ s, 0 ≤ s → b s = Real.exp (-s / S.penetrationDepth 𝓕) • b 0 := fun s hs => by
    simpa [hb] using S.magneticField_eq_exp_neg_div_penetrationDepth_smul_of_bounded h hV hJ t
      hE hL hb hbdd (s • Space.basis 0) (by simpa using hs)
  have hderiv : ∀ i, _root_.deriv (fun s => b s i) (x 0) =
      -(Real.exp (-x 0 / S.penetrationDepth 𝓕) / S.penetrationDepth 𝓕) * b 0 i := fun i => by
    have hg : HasDerivAt (fun s => Real.exp (-s / S.penetrationDepth 𝓕) * b 0 i)
        (-(Real.exp (-x 0 / S.penetrationDepth 𝓕) / S.penetrationDepth 𝓕) * b 0 i) (x 0) := by
      exact (((hasDerivAt_neg (x 0)).div_const (S.penetrationDepth 𝓕)).exp.mul_const
        (b 0 i)).congr_deriv (by ring)
    exact (uniqueDiffOn_Ici 0 _ hx).eq_deriv _
      ((contDiff_euclidean.mp hbC i).differentiable one_ne_zero _).hasDerivAt.hasDerivWithinAt
      (hg.hasDerivWithinAt.congr_of_mem (fun s hs => by simp [hdec s hs]) hx)
  have hamp := ampereLaw V J t x h hV hJ
  rw [hE x, smul_zero, smul_zero, add_zero, show V.magneticField 𝓕.c t = fun y => b (y 0) from
    funext hb, curl_comp_eval_zero b, hderiv, hderiv] at hamp
  rw [← inv_smul_smul₀ 𝓕.μ₀_ne_zero (J.currentDensity 𝓕.c t x), ← hamp]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv] <;> ring

/-- The size of the screening supercurrent below a flat surface. The sample fills the half-space
`x₀ ≥ 0`, where the second London equation holds, and the electric field is static. The magnetic
field depends only on the depth, `B(x) = b(x₀)`, and is bounded in the sample. Then inside the
sample `|J(x)| = e^{-x₀/λ} / (μ₀ λ) |b(0)|`. Here `b(0)` is the magnetic field at the surface,
`λ` is the penetration depth and `μ₀` is the permeability of free space. The size of the current
is set by the full surface field `|b(0)|`, because `b(0)` has no component along the normal. -/
lemma norm_currentDensity_eq_exp_neg_div_penetrationDepth_mul_of_bounded (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (hL : ∀ x : Space, 0 ≤ x 0 →
      S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, V.magneticField 𝓕.c t x = b (x 0))
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (x : Space) (hx : 0 ≤ x 0) :
    ‖J.currentDensity 𝓕.c t x‖ =
      Real.exp (-x 0 / S.penetrationDepth 𝓕) / (𝓕.μ₀ * S.penetrationDepth 𝓕) * ‖b 0‖ := by
  have hl := S.penetrationDepth_pos 𝓕
  have h0 : b 0 0 = 0 := by
    simpa [hb] using S.magneticField_component_zero_eq_zero h hV hJ t hE hL hb 0
  rw [S.currentDensity_eq_exp_neg_div_penetrationDepth_smul_of_bounded h hV hJ t hE hL hb hbdd x
    hx, norm_smul, Real.norm_of_nonneg (by have := 𝓕.μ₀_pos; positivity)]
  congr 1
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, h0, add_comm]

/-!

## F. The total screening current

Adding up the supercurrent over all depths below a point of the surface gives the total
screening current per unit length of surface. It is `(0, b₂(0), -b₁(0)) / μ₀ = (b(0) × ê₀) / μ₀`,
where `ê₀` is the unit normal pointing into the sample. It does not depend on the penetration
depth. This is the surface current that would screen the field `b(0)` in a thin sheet. It is
also what Ampère's law requires for the field to fall from `b(0)` at the surface to zero deep
inside.

-/

/-- The total screening current below a flat surface. The sample fills the half-space `x₀ ≥ 0`,
where the second London equation holds, and the electric field is static. The magnetic field
depends only on the depth, `B(x) = b(x₀)`, and is bounded in the sample. Then, below any point
`y` of the surface `y₀ = 0`, the supercurrent integrated over the depth is
`∫₀^∞ J(y + s ê₀) ds = (0, b₂(0), -b₁(0)) / μ₀`. Here `b(0)` is the magnetic field at the
surface, `ê₀` is the unit normal pointing into the sample and `μ₀` is the permeability of free
space. -/
lemma integral_currentDensity_Ioi_eq_of_bounded (h : IsExtrema 𝓕 V J)
    (hV : ContDiff ℝ ∞ V) (hJ : ContDiff ℝ ∞ J) (t : Time)
    (hE : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0)
    (hL : ∀ x : Space, 0 ≤ x 0 →
      S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x)
    {b : ℝ → EuclideanSpace ℝ (Fin 3)} (hb : ∀ x : Space, V.magneticField 𝓕.c t x = b (x 0))
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (y : Space) (hy : y 0 = 0) :
    ∫ s in Set.Ioi (0 : ℝ), J.currentDensity 𝓕.c t (y + s • Space.basis 0) =
      𝓕.μ₀⁻¹ • WithLp.toLp 2 ![0, b 0 2, -b 0 1] := by
  have hl := S.penetrationDepth_pos 𝓕
  have hpt : ∀ s : ℝ, (y + s • Space.basis 0 : Space) 0 = s := fun s => by simp [hy]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s hs =>
    S.currentDensity_eq_exp_neg_div_penetrationDepth_smul_of_bounded h hV hJ t hE hL hb hbdd _
      (by rw [hpt]; exact le_of_lt hs)), integral_smul_const]
  congr 1
  simp_rw [hpt, div_eq_mul_inv _ (𝓕.μ₀ * _)]
  rw [MeasureTheory.integral_mul_const, show (fun s => Real.exp (-s / S.penetrationDepth 𝓕)) =
    fun s => Real.exp (-(S.penetrationDepth 𝓕)⁻¹ * s) from funext fun s => by ring_nf,
    integral_exp_mul_Ioi (by simpa using hl) 0]
  field_simp
  simp

end LondonSuperconductor

end Electromagnetism
