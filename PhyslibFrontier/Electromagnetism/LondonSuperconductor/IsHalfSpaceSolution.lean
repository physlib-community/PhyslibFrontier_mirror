/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticField
public import PhyslibFrontier.Electromagnetism.LondonSuperconductor.MeissnerEffect
public import PhyslibFrontier.Mathematics.ForMathlib.ODE.ExponentialSolutions
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Curl
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Div
public import PhyslibFrontier.SpaceAndTime.Space.Derivatives.Laplacian
/-!

# Screening of a magnetic field below a flat superconducting surface

## i. Overview

A superconductor fills the half-space `x₀ ≥ 0`. Its flat surface is the plane `x₀ = 0`, so `x₀`
is the depth below the surface. In this module we find the magnetic field `B` and the supercurrent
density `J` inside it. The magnetic field depends only on the depth, and the electric field is
static.

A field that stays bounded in the sample decays as `B(x) = e^{-x₀/λ} B(0)`. Here `B(0)` is the
field at the surface and `λ` is the London penetration depth. So the field only reaches a distance
of about `λ` into the sample. This is the Meissner effect below a flat surface.

The field is parallel to the surface. It is screened by a supercurrent that also flows parallel to
the surface, at right angles to the field. The current decays with depth as the field does. Its sum
over all depths does not depend on the penetration depth.

We take the current density in Maxwell's equations to be the supercurrent alone. This is exact
at zero temperature, where there are no normal electrons. It also holds when the supercurrent
is steady. The first London equation then gives `E = 0`, so no normal current flows.

Physlib's Maxwell equations (`IsExtrema`) hold on all of space, with a smooth potential and
current. The second London equation is assumed only inside the sample. The region outside may hold
any smooth current for which the field still depends only on `x₀`. A sample in vacuum is not
covered. There the supercurrent jumps to zero at the surface, so it is not smooth.

## ii. Key results

All are in the namespace `LondonSuperconductor`.

- `IsHalfSpaceSolution` : a solution of the London theory for a superconductor filling the
  half-space `x₀ ≥ 0`. The electric field is static and the magnetic field depends only on the
  depth.
- `IsHalfSpaceSolution.magneticField_eq_exp_smul` : a bounded field decays as
  `B(x) = e^{-x₀/λ} B(0)`.
- `IsHalfSpaceSolution.magneticField_apply_zero_eq_zero` : the field has no component normal to the
  surface.
- `IsHalfSpaceSolution.currentDensity_eq_exp_smul` : the screening supercurrent is
  `J(x) = e^{-x₀/λ} / (μ₀ λ) (0, B₂(0), -B₁(0))`.
- `IsHalfSpaceSolution.norm_currentDensity_eq` : its size is `|J(x)| = e^{-x₀/λ} / (μ₀ λ) |B(0)|`.
- `IsHalfSpaceSolution.integral_currentDensity_Ioi_eq` : the total screening current per unit length
  of surface is `(0, B₂(0), -B₁(0)) / μ₀`.

## iii. Table of contents

- A. Solutions in a half-space
- B. Decay of the magnetic field
- C. The field is parallel to the surface
- D. The screening supercurrent
- E. The total screening current

## iv. References

* F. London and H. London, The Electromagnetic Equations of the Supraconductor,
  Proc. R. Soc. Lond. A 149 (1935), 71–88, section 1, p. 72. Equation (5) is the screening
  equation `Δᵥ B = (1 / λ²) B`, in the units of the paper. Its solutions decrease exponentially
  away from the surface.
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1935.0048#page=2>.
  [ref: london_london_1935]
* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 12.9, pp. 603–604 (the penetration
  depth and the decay of the field into a superconductor). [ref: jackson1999classical]
* Wikipedia contributors, London equations, section London penetration depth. A field parallel to
  a flat surface decays as `e^{-x₀/λ}`, where `x₀` is the depth.
  <https://en.wikipedia.org/wiki/London_equations#London_penetration_depth>.
  [ref: wikipedia_london_equations]
* Wikipedia contributors, Meissner effect, section Explanation. Currents near the surface
  shield the bulk from the applied field.
  <https://en.wikipedia.org/wiki/Meissner_effect#Explanation>. [ref: wikipedia_meissner_effect]

-/

@[expose] public section

namespace Electromagnetism

open Time Space ElectromagneticPotential ThreeDimension ContDiff

namespace LondonSuperconductor

/-!

## A. Solutions in a half-space

-/

/-- A superconductor fills the half-space `x₀ ≥ 0`. This is a solution of the London theory for it
at the time `t`, with a static electric field. The magnetic field depends only on the depth `x₀`
below the flat surface. The smooth electromagnetic potential `V` and supercurrent `J` obey Maxwell's
equations in all of space. The second London equation holds in the sample. -/
structure IsHalfSpaceSolution (S : LondonSuperconductor) (𝓕 : FreeSpace)
    (V : ElectromagneticPotential 3) (J : LorentzCurrentDensity 3) (t : Time) : Prop where
  /-- The potential and the supercurrent obey Maxwell's equations. -/
  isExtrema : IsExtrema 𝓕 V J
  /-- The potential is smooth. -/
  contDiff_potential : ContDiff ℝ ∞ V
  /-- The supercurrent is smooth. -/
  contDiff_current : ContDiff ℝ ∞ J
  /-- The electric field is static at the time `t`. -/
  time_deriv_electricField_eq_zero : ∀ x, ∂ₜ (fun t => V.electricField 𝓕.c t x) t = 0
  /-- The second London equation `Λ ∇ × J = - B` holds inside the sample at the time `t`. Here `J`
  is the supercurrent density, `B` is the magnetic field and `Λ` is the London parameter. -/
  londonParameter_smul_curl_currentDensity_eq_neg_magneticField : ∀ x : Space, 0 ≤ x 0 →
    S.londonParameter • (∇ ⨯ J.currentDensity 𝓕.c t) x = - V.magneticField 𝓕.c t x
  /-- The magnetic field takes the same value at any two points of the same depth. -/
  magneticField_congr : ∀ x y : Space, x 0 = y 0 →
    V.magneticField 𝓕.c t x = V.magneticField 𝓕.c t y

namespace IsHalfSpaceSolution

variable {S : LondonSuperconductor} {𝓕 : FreeSpace} {V : ElectromagneticPotential 3}
  {J : LorentzCurrentDensity 3} {t : Time}

/-- The magnetic field at a point is the field at the same depth on the `x₀`-axis. -/
lemma magneticField_eq_magneticField_smul_basis_zero (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (x : Space) :
    V.magneticField 𝓕.c t x = V.magneticField 𝓕.c t (x 0 • Space.basis 0) :=
  h.magneticField_congr _ _ (by simp)

/-- The components of the magnetic field are twice continuously differentiable functions of the
depth `s`. -/
lemma contDiff_magneticField_smul_basis_zero (h : S.IsHalfSpaceSolution 𝓕 V J t) (i : Fin 3) :
    ContDiff ℝ 2 fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) i :=
  contDiff_euclidean.mp (V.contDiff_of_magneticField_eq_comp_eval
    (h.contDiff_potential.of_le (by simp)) t h.magneticField_eq_magneticField_smul_basis_zero) i

/-- Ampère's law with a static electric field is `μ₀ J = ∇ × B`. For a magnetic field `B` that
depends only on the depth `s`, the curl is `(0, -∂B₂/∂s, ∂B₁/∂s)`. Here `J` is the supercurrent
density and `μ₀` is the permeability of free space. -/
lemma μ₀_smul_currentDensity_eq (h : S.IsHalfSpaceSolution 𝓕 V J t) (x : Space) :
    𝓕.μ₀ • J.currentDensity 𝓕.c t x = WithLp.toLp 2
      ![0, -_root_.deriv (fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) 2) (x 0),
        _root_.deriv (fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) 1) (x 0)] := by
  have hamp := ampereLaw V J t x h.isExtrema h.contDiff_potential h.contDiff_current
  rw [h.time_deriv_electricField_eq_zero x, smul_zero, smul_zero, add_zero,
    funext h.magneticField_eq_magneticField_smul_basis_zero,
    curl_comp_eval_zero fun s => V.magneticField 𝓕.c t (s • Space.basis 0)] at hamp
  exact hamp.symm

/-- The supercurrent at a point is the supercurrent at the same depth on the `x₀`-axis. -/
lemma currentDensity_eq_currentDensity_smul_basis_zero (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (x : Space) :
    J.currentDensity 𝓕.c t x = J.currentDensity 𝓕.c t (x 0 • Space.basis 0) :=
  smul_right_injective _ 𝓕.μ₀_ne_zero (by simp [h.μ₀_smul_currentDensity_eq])

/-!

## B. Decay of the magnetic field

For a field that depends only on the depth, the screening equation `Δᵥ B = (1 / λ²) B` becomes an
ordinary differential equation in the depth. Its solutions are combinations of `e^{-x₀/λ}` and
`e^{x₀/λ}`. The second grows without bound into the sample, so a bounded field decays.

-/

/-- The screening equation `∂²B/∂s² = (1 / λ²) B` holds for each component of the magnetic field `B`
at the depth `s` in the sample. Here `λ` is the penetration depth. -/
lemma deriv_deriv_magneticField_smul_basis_zero (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (i : Fin 3) {s : ℝ} (hs : 0 ≤ s) :
    _root_.deriv (_root_.deriv fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) i) s =
      1 / S.penetrationDepth 𝓕 ^ 2 * V.magneticField 𝓕.c t (s • Space.basis 0) i := by
  have hscreen := congrArg (· i) (S.laplacianVec_magneticField_apply_eq h.isExtrema
    h.contDiff_potential h.contDiff_current t h.time_deriv_electricField_eq_zero (s • Space.basis 0)
    (h.londonParameter_smul_curl_currentDensity_eq_neg_magneticField _ (by simpa using hs)))
  simp only [laplacianVec_apply, PiLp.smul_apply, smul_eq_mul] at hscreen
  rw [← hscreen,
    funext fun x => congrArg (· i) (h.magneticField_eq_magneticField_smul_basis_zero x),
    laplacian_comp_eval fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) i]
  simp

/-- The Meissner effect below a flat surface. A magnetic field that is bounded in the sample decays
with the depth `x₀` as `B(x) = e^{-x₀/λ} B(0)`, where `B(0)` is the field at the surface and `λ` is
the penetration depth. -/
lemma magneticField_eq_exp_smul (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (x : Space) (hx : 0 ≤ x 0) :
    V.magneticField 𝓕.c t x =
      Real.exp (-x 0 / S.penetrationDepth 𝓕) • V.magneticField 𝓕.c t 0 := by
  obtain ⟨C, hC⟩ := hbdd
  ext i
  have hexp := Real.eq_exp_neg_mul_mul_of_deriv_deriv_eq_of_bounded
    (inv_pos.mpr (S.penetrationDepth_pos 𝓕)) (h.contDiff_magneticField_smul_basis_zero i)
    (fun s hs => by rw [h.deriv_deriv_magneticField_smul_basis_zero i hs, inv_pow, one_div])
    ⟨C, fun s hs => (PiLp.norm_apply_le _ i).trans (hC _ (by simpa using hs))⟩ hx
  rw [h.magneticField_eq_magneticField_smul_basis_zero x, hexp, zero_smul,
    PiLp.smul_apply, smul_eq_mul, neg_mul, inv_mul_eq_div, neg_div]

/-!

## C. The field is parallel to the surface

By Ampère's law the supercurrent also depends only on the depth, so its curl has no component along
the normal. The second London equation then makes the normal component of the field vanish inside
the sample. Gauss's law `∇ ⬝ B = 0` makes this component the same at every depth, so it vanishes
outside too.

-/

/-- The magnetic field has no component normal to the surface, inside or outside the sample. -/
lemma magneticField_apply_zero_eq_zero (h : S.IsHalfSpaceSolution 𝓕 V J t) (x : Space) :
    V.magneticField 𝓕.c t x 0 = 0 := by
  have hconst (s : ℝ) :
      V.magneticField 𝓕.c t (s • Space.basis 0) 0 = V.magneticField 𝓕.c t 0 0 := by
    have hderiv (s : ℝ) :
        _root_.deriv (fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) 0) s = 0 := by
      have hdiv := gaussLawMagnetic (𝓕 := 𝓕) V t (s • Space.basis 0) h.contDiff_potential
      rw [funext h.magneticField_eq_magneticField_smul_basis_zero,
        div_comp_eval fun s => V.magneticField 𝓕.c t (s • Space.basis 0)] at hdiv
      simpa using hdiv
    simpa using is_const_of_deriv_eq_zero
      ((h.contDiff_magneticField_smul_basis_zero 0).differentiable (by simp)) hderiv s 0
  have hcurl : (∇ ⨯ J.currentDensity 𝓕.c t) 0 0 = 0 := by
    rw [funext h.currentDensity_eq_currentDensity_smul_basis_zero,
      curl_comp_eval_zero fun s => J.currentDensity 𝓕.c t (s • Space.basis 0)]
    simp
  have hL := congrArg (· 0)
    (h.londonParameter_smul_curl_currentDensity_eq_neg_magneticField 0 (by simp))
  simp only [PiLp.smul_apply, PiLp.neg_apply, hcurl, smul_zero] at hL
  rw [h.magneticField_eq_magneticField_smul_basis_zero, hconst, ← neg_eq_zero, ← hL]

/-!

## D. The screening supercurrent

Ampère's law, with the decay of the field, gives the supercurrent that screens the field.

-/

/-- The screening supercurrent. For a magnetic field `B` that is bounded in the sample, the
supercurrent at the depth `x₀` is `J(x) = e^{-x₀/λ} / (μ₀ λ) (0, B₂(0), -B₁(0))`. Here `B(0)` is the
field at the surface, `λ` is the penetration depth and `μ₀` is the permeability of free space. -/
lemma currentDensity_eq_exp_smul (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (x : Space) (hx : 0 ≤ x 0) :
    J.currentDensity 𝓕.c t x =
      (Real.exp (-x 0 / S.penetrationDepth 𝓕) / (𝓕.μ₀ * S.penetrationDepth 𝓕)) •
        WithLp.toLp 2 ![0, V.magneticField 𝓕.c t 0 2, -V.magneticField 𝓕.c t 0 1] := by
  have hderiv (i : Fin 3) :
      _root_.deriv (fun s : ℝ => V.magneticField 𝓕.c t (s • Space.basis 0) i) (x 0) =
        -(Real.exp (-x 0 / S.penetrationDepth 𝓕) / S.penetrationDepth 𝓕) *
          V.magneticField 𝓕.c t 0 i := by
    have hexp : HasDerivAt
        (fun s => Real.exp (-s / S.penetrationDepth 𝓕) * V.magneticField 𝓕.c t 0 i)
        (-(Real.exp (-x 0 / S.penetrationDepth 𝓕) / S.penetrationDepth 𝓕) *
          V.magneticField 𝓕.c t 0 i) (x 0) :=
      (((hasDerivAt_neg (x 0)).div_const (S.penetrationDepth 𝓕)).exp.mul_const _).congr_deriv
        (by ring)
    exact (uniqueDiffOn_Ici 0 _ hx).eq_deriv _
      ((h.contDiff_magneticField_smul_basis_zero i).differentiable
        two_ne_zero _).hasDerivAt.hasDerivWithinAt
      (hexp.hasDerivWithinAt.congr_of_mem (fun s hs => by
        simp [h.magneticField_eq_exp_smul hbdd (s • Space.basis 0) (by simpa using hs)]) hx)
  rw [← inv_smul_smul₀ 𝓕.μ₀_ne_zero (J.currentDensity 𝓕.c t x),
    h.μ₀_smul_currentDensity_eq, hderiv, hderiv]
  ext i
  fin_cases i <;> simp [div_eq_mul_inv] <;> ring

/-- The size of the screening supercurrent `J` at the depth `x₀` is
`|J(x)| = e^{-x₀/λ} / (μ₀ λ) |B(0)|`, for a magnetic field `B` that is bounded in the sample. Here
`λ` is the penetration depth and `μ₀` is the permeability of free space. -/
lemma norm_currentDensity_eq (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (x : Space) (hx : 0 ≤ x 0) :
    ‖J.currentDensity 𝓕.c t x‖ =
      Real.exp (-x 0 / S.penetrationDepth 𝓕) / (𝓕.μ₀ * S.penetrationDepth 𝓕) *
        ‖V.magneticField 𝓕.c t 0‖ := by
  have hl := S.penetrationDepth_pos 𝓕
  have hμ := 𝓕.μ₀_pos
  rw [h.currentDensity_eq_exp_smul hbdd x hx, norm_smul, Real.norm_of_nonneg (by positivity)]
  congr 1
  simp [EuclideanSpace.norm_eq, Fin.sum_univ_three, h.magneticField_apply_zero_eq_zero, add_comm]

/-!

## E. The total screening current

Adding up the supercurrent over all depths below a point of the surface gives the total screening
current per unit length of surface. It is what Ampère's law requires for the field to fall from
`B(0)` at the surface to zero deep inside.

-/

/-- The total screening current below a point `y` of the surface is
`∫₀^∞ J(y + s ê₀) ds = (0, B₂(0), -B₁(0)) / μ₀`, for a magnetic field `B` that is bounded in the
sample. Here `J` is the supercurrent density and `s` is the depth. The unit normal `ê₀` points into
the sample and `μ₀` is the permeability of free space. -/
lemma integral_currentDensity_Ioi_eq (h : S.IsHalfSpaceSolution 𝓕 V J t)
    (hbdd : ∃ C, ∀ x : Space, 0 ≤ x 0 → ‖V.magneticField 𝓕.c t x‖ ≤ C)
    (y : Space) (hy : y 0 = 0) :
    ∫ s in Set.Ioi (0 : ℝ), J.currentDensity 𝓕.c t (y + s • Space.basis 0) =
      𝓕.μ₀⁻¹ • WithLp.toLp 2 ![0, V.magneticField 𝓕.c t 0 2, -V.magneticField 𝓕.c t 0 1] := by
  have hl := S.penetrationDepth_pos 𝓕
  have hdepth (s : ℝ) : (y + s • Space.basis 0 : Space) 0 = s := by simp [hy]
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi (fun s hs =>
    h.currentDensity_eq_exp_smul hbdd _ (by rw [hdepth]; exact le_of_lt hs)), integral_smul_const]
  congr 1
  simp_rw [hdepth, div_eq_mul_inv _ (𝓕.μ₀ * _)]
  rw [MeasureTheory.integral_mul_const, show (fun s => Real.exp (-s / S.penetrationDepth 𝓕)) =
    fun s => Real.exp (-(S.penetrationDepth 𝓕)⁻¹ * s) from funext fun s => by ring_nf,
    integral_exp_mul_Ioi (by simpa using hl) 0]
  field_simp
  simp

end IsHalfSpaceSolution

end LondonSuperconductor

end Electromagnetism
