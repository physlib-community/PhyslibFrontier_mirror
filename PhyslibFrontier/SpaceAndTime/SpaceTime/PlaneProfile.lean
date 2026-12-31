/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.SpaceAndTime.SpaceTime.DAlembertian
/-!

# Real plane profiles on spacetime

## i. Overview

A profile depends on the event only through `ct - s z`. The dimensionless parameter `s`
is the signed inverse phase velocity in units with light speed one. We allow any slope
so that the wave equation can select the two lightlike directions. Unlike a Fourier mode,
the profile need not be periodic.

## ii. Key results

- `SpaceTime.planeProfile` : a real field with planar wavefronts normal to the third axis.
- `SpaceTime.dAlembertian_planeProfile` : the wave operator on a plane profile.
- `SpaceTime.dAlembertian_planeProfile_eq_zero_iff` : the null and affine cases.

## iii. Table of contents

- A. Plane profiles
- B. Coordinate derivatives
- C. The wave equation

## iv. References

* É. É. Flanagan and S. A. Hughes, The basics of gravitational wave theory, Section 2.1,
  plane waves in the transverse traceless gauge.
  <https://arxiv.org/pdf/gr-qc/0501041#page=8>. [ref: flanagan_hughes_2005]

-/

@[expose] public section

namespace SpaceTime

open Sum Lorentz.Vector
open scoped minkowskiMatrix

/-!

## A. Plane profiles

-/

/-- A real profile `f` evaluated at `ct - s z`, where `ct` is the time coordinate,
`z` is the third spatial coordinate and `s` is the slope of a constant-phase line
in the `(z, ct)` plane. -/
noncomputable def planeProfile (s : ℝ) (f : ℝ → ℝ) (x : SpaceTime 3) : ℝ :=
  f (x (inl 0) - s * x (inr 2))

variable (s : ℝ) {f : ℝ → ℝ}

lemma planeProfile_apply (f : ℝ → ℝ) (x : SpaceTime 3) :
    planeProfile s f x = f (x (inl 0) - s * x (inr 2)) := rfl

/-- Sampling on the time axis recovers the original profile. -/
@[simp]
lemma planeProfile_smul_basis_time (f : ℝ → ℝ) (t : ℝ) :
    planeProfile s f (t • basis (inl 0)) = f t := by
  simp [planeProfile_apply, basis_apply]

lemma planeProfile_injective : Function.Injective (planeProfile s) := by
  intro f g h
  funext t
  simpa using congrFun h (t • basis (inl 0))

lemma planeProfile_eq_comp (f : ℝ → ℝ) :
    planeProfile s f = f ∘ (coordCLM (inl 0) - s • coordCLM (inr 2) : SpaceTime 3 →L[ℝ] ℝ) :=
  rfl

lemma contDiff_planeProfile {n : WithTop ℕ∞} (hf : ContDiff ℝ n f) :
    ContDiff ℝ n (planeProfile s f) := by
  rw [planeProfile_eq_comp]
  exact hf.comp (ContinuousLinearMap.contDiff _)

/-!

## B. Coordinate derivatives

-/

/-- A coordinate derivative of a plane profile is weighted by the corresponding component
of the phase gradient. -/
lemma deriv_planeProfile (hf : Differentiable ℝ f) (μ : Fin 1 ⊕ Fin 3) :
    ∂_ μ (planeProfile s f) = fun x =>
      (basis μ (inl 0) - s * basis μ (inr 2)) * planeProfile s (_root_.deriv f) x := by
  let L : SpaceTime 3 →L[ℝ] ℝ := coordCLM (inl 0) - s • coordCLM (inr 2)
  funext x
  rw [deriv_eq, planeProfile_eq_comp, fderiv_comp x (hf (L x)) (L.differentiable x),
    ContinuousLinearMap.comp_apply, L.fderiv, fderiv_eq_smul_deriv]
  rfl

/-- A plane profile is constant along the first transverse direction. -/
lemma deriv_planeProfile_first_transverse_eq_zero (hf : Differentiable ℝ f) :
    ∂_ (inr 0) (planeProfile s f) = 0 := by
  simp [deriv_planeProfile s hf, basis_apply, Pi.zero_def]

/-- A plane profile is constant along the second transverse direction. -/
lemma deriv_planeProfile_second_transverse_eq_zero (hf : Differentiable ℝ f) :
    ∂_ (inr 1) (planeProfile s f) = 0 := by
  simp [deriv_planeProfile s hf, basis_apply, Pi.zero_def]

/-- For a plane profile with unit coefficient of coordinate time in the phase,
the coordinate time derivative equals the derivative with respect to phase. -/
lemma deriv_planeProfile_time (hf : Differentiable ℝ f) :
    ∂_ (inl 0) (planeProfile s f) = planeProfile s (_root_.deriv f) := by
  simp [deriv_planeProfile s hf, basis_apply]

/-- The longitudinal derivative of a plane profile is minus its phase slope times its
coordinate time derivative. -/
lemma deriv_planeProfile_longitudinal (hf : Differentiable ℝ f) :
    ∂_ (inr 2) (planeProfile s f) = fun x => -s * ∂_ (inl 0) (planeProfile s f) x := by
  simp [deriv_planeProfile s hf, basis_apply]

/-- For a plane profile with unit coefficient of coordinate time in the phase,
the second coordinate time derivative equals the second derivative with respect to phase. -/
lemma deriv_deriv_planeProfile_time (hf : ContDiff ℝ 2 f) :
    ∂_ (inl 0) (∂_ (inl 0) (planeProfile s f)) =
      planeProfile s (_root_.deriv (_root_.deriv f)) := by
  rw [deriv_planeProfile_time s (hf.differentiable (by decide)),
    deriv_planeProfile_time s ((hf.deriv' (n := 1)).differentiable one_ne_zero)]

/-!

## C. The wave equation

-/

/-- The wave operator multiplies the second profile derivative by the Minkowski square
of the phase gradient. -/
lemma dAlembertian_planeProfile (hf : ContDiff ℝ 2 f) :
    dAlembertian (planeProfile s f) = fun x =>
      (1 - s ^ 2) * planeProfile s (_root_.deriv (_root_.deriv f)) x := by
  have hd := hf.differentiable (by decide)
  have hd' := (hf.deriv' (n := 1)).differentiable one_ne_zero
  funext x
  simp only [dAlembertian_apply, Fintype.sum_sum_type, Fin.sum_univ_three,
    deriv_planeProfile s hd, deriv_const_mul _ _ ((contDiff_planeProfile s
      (hf.deriv' (n := 1))).differentiable one_ne_zero), deriv_planeProfile s hd']
  simp [basis_apply]
  ring

/-- A plane profile solves the homogeneous wave equation exactly for a null phase gradient
or an identically vanishing second profile derivative. -/
lemma dAlembertian_planeProfile_eq_zero_iff (hf : ContDiff ℝ 2 f) :
    dAlembertian (planeProfile s f) = 0 ↔
      s ^ 2 = 1 ∨ _root_.deriv (_root_.deriv f) = 0 := by
  rw [dAlembertian_planeProfile s hf]
  constructor
  · intro h
    by_cases hs : s ^ 2 = 1
    · exact Or.inl hs
    right
    funext t
    have ht := congrFun h (t • basis (inl 0))
    simp only [planeProfile_smul_basis_time, Pi.zero_apply] at ht
    exact (mul_eq_zero.mp ht).resolve_left (sub_ne_zero.mpr (Ne.symm hs))
  · rintro (hs | h)
    · simp [hs, Pi.zero_def]
    · simp [h, planeProfile_apply, Pi.zero_def]

end SpaceTime
