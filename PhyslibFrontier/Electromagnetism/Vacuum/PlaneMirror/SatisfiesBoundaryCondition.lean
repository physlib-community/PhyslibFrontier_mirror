/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Kinematics.MagneticFluxThrough
public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.Basic
/-!

# The boundary condition at a plane mirror

## i. Overview

On the surface of a perfect conductor the electric field has no component along the surface. In
this module we define this boundary condition for the electric field at a plane mirror, and use
it to derive how the mirror reflects a plane wave. The boundary condition itself is taken as
given, not derived from Maxwell's equations.

Suppose an incident and an outgoing plane wave together meet the boundary condition at all
times, and the incident field along the mirror is not constant. Then the two waves have the
same phase everywhere on the mirror. An outgoing wave which does not travel in the incident
direction therefore obeys the law of reflection. If both waves are also transverse, the
electric field of the outgoing wave is that of `PlaneMirror.reflectedPlaneWave`.

The boundary condition on the electric field also constrains the magnetic field on the mirror.
Take any electromagnetic potential whose electric field meets it. Faraday's law shows that the
magnetic flux through any parallelogram lying in the mirror does not change in time. In three
dimensions this flux measures the normal component of the magnetic field. So if it vanishes at
one time, for example before a wave arrives, it vanishes at all times. This is the second
boundary condition at a perfect conductor.

## ii. Key results

- `PlaneMirror.SatisfiesBoundaryCondition` : the boundary condition on an electric field at the
  mirror.
- `PlaneMirror.SatisfiesBoundaryCondition.inner_fderiv_eq_zero` : on the mirror, the electric
  field along the mirror does not change along the mirror.
- `PlaneMirror.SatisfiesBoundaryCondition.inner_direction_eq` : the matching of phases on the
  mirror.
- `PlaneMirror.SatisfiesBoundaryCondition.eq_reflectDirection` : the law of reflection, derived
  from the boundary condition.
- `PlaneMirror.SatisfiesBoundaryCondition.eq_reflectedElectricFunction` : the electric field
  profile of the reflected wave, derived from the boundary condition.
- `PlaneMirror.SatisfiesBoundaryCondition.time_deriv_magneticFluxThrough_eq_zero` : Faraday's
  law on the mirror: the magnetic flux through a parallelogram with edges `v`, `w` along the
  mirror does not change in time.
- `PlaneMirror.SatisfiesBoundaryCondition.magneticFluxThrough_eq_zero_of_eq_zero` : this flux
  vanishes on the mirror at all times if it does at one time. In three dimensions, the normal
  component of the magnetic field on the mirror stays zero.

## iii. Table of contents

- A. The boundary condition at a mirror
- B. Matching the fields and phases on the mirror
- C. The law of reflection
- D. The electric field of the reflected wave
- E. The magnetic field on the mirror

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 7.3 (law of reflection from the
  matching of phases on the surface) and section 8.1 (fields at the surface of a perfect
  conductor). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ClassicalMechanics
open scoped InnerProductSpace Time

namespace PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-!

## A. The boundary condition at a mirror

-/

/-- The boundary condition at a perfectly conducting mirror: at all times, the electric field on
the mirror has no component along the mirror. -/
def SatisfiesBoundaryCondition (E : Time → Space d → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t x, ⟪x, M.normal.unit⟫_ℝ = 0 → ∀ v : Space d, ⟪v, M.normal.unit⟫_ℝ = 0 →
    ⟪E t x, basis.repr v⟫_ℝ = 0

/-- An incident plane wave together with its reflected wave meets the boundary condition. -/
lemma satisfiesBoundaryCondition_planeWave_add_reflectedPlaneWave
    (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Direction d) :
    M.SatisfiesBoundaryCondition (planeWave E₀ c s + M.reflectedPlaneWave E₀ c s) :=
  fun t _ hx _ hv => M.inner_planeWave_add_reflectedPlaneWave_eq_zero E₀ c s t hx hv

variable {M}

/-- On the mirror the component of the electric field along a direction `w` of the mirror is
zero. So at a point of the mirror its rate of change along any direction `v` of the mirror is
zero too. -/
lemma SatisfiesBoundaryCondition.inner_fderiv_eq_zero
    {E : Time → Space d → EuclideanSpace ℝ (Fin d)} (h : M.SatisfiesBoundaryCondition E)
    (t : Time) (hE : Differentiable ℝ (E t)) {x : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0)
    {v w : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) (hw : ⟪w, M.normal.unit⟫_ℝ = 0) :
    ⟪fderiv ℝ (E t) x v, basis.repr w⟫_ℝ = 0 := by
  have hz := (((hE x).hasFDerivAt.hasLineDerivAt v).inner ℝ
    (hasDerivAt_const (0 : ℝ) (basis.repr w))).deriv
  have h0 : (fun τ : ℝ => ⟪E t (x + τ • v), basis.repr w⟫_ℝ) = fun _ => 0 := by
    funext τ
    refine h t _ ?_ w hw
    rw [inner_add_left, real_inner_smul_left, hx, hv, mul_zero, add_zero]
  rw [h0, _root_.deriv_const, inner_zero_right, zero_add] at hz
  exact hz.symm

/-!

## B. Matching the fields and phases on the mirror

We start from an incident plane wave with profile `E₀` and direction `s`, and an outgoing plane
wave with profile `E₁` and direction `s'`. From the boundary condition on their total electric
field we determine `s'` and `E₁`.

-/

variable {E₀ E₁ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} {s s' : Direction d}

/-- At every point `x` of the mirror, the components of the two waves along the mirror cancel.
When the incident wave has phase `u` there, the phase of the outgoing wave is `u` plus the
component of `x` along the outgoing direction minus its component along the incident
direction. -/
lemma SatisfiesBoundaryCondition.inner_add_inner_eq_zero
    (h : M.SatisfiesBoundaryCondition (planeWave E₀ c s + planeWave E₁ c s')) (hc : c ≠ 0)
    {x v : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0) (hv : ⟪v, M.normal.unit⟫_ℝ = 0) (u : ℝ) :
    ⟪E₀ u, basis.repr v⟫_ℝ +
      ⟪E₁ (u + (⟪x, s'.unit⟫_ℝ - ⟪x, s.unit⟫_ℝ)), basis.repr v⟫_ℝ = 0 := by
  have h' := h ⟨(⟪x, s.unit⟫_ℝ - u) / c⟩ x hx v hv
  rw [Pi.add_apply, Pi.add_apply, planeWave_eq, planeWave_eq, inner_add_left,
    mul_div_cancel₀ _ hc, sub_sub_cancel] at h'
  rw [← h']
  congr 3
  ring

/-- The profile of the outgoing wave along the mirror is minus that of the incident wave. -/
lemma SatisfiesBoundaryCondition.inner_eq_neg_inner
    (h : M.SatisfiesBoundaryCondition (planeWave E₀ c s + planeWave E₁ c s')) (hc : c ≠ 0)
    {v : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) (u : ℝ) :
    ⟪E₁ u, basis.repr v⟫_ℝ = -⟪E₀ u, basis.repr v⟫_ℝ := by
  have h0 := h.inner_add_inner_eq_zero hc (inner_zero_left _) hv u
  rw [inner_zero_left, inner_zero_left, sub_zero, add_zero] at h0
  linarith

/-- The matching of phases, Jackson, section 7.3. If the incident field along the mirror is not
constant, the two waves have the same phase at every point of the mirror. -/
lemma SatisfiesBoundaryCondition.inner_direction_eq
    (h : M.SatisfiesBoundaryCondition (planeWave E₀ c s + planeWave E₁ c s')) (hc : c ≠ 0)
    {v : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) {u₁ u₂ : ℝ}
    (hE : ⟪E₀ u₁, basis.repr v⟫_ℝ ≠ ⟪E₀ u₂, basis.repr v⟫_ℝ)
    {x : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0) :
    ⟪x, s'.unit⟫_ℝ = ⟪x, s.unit⟫_ℝ := by
  by_contra hne
  have hy : ⟪((u₂ - u₁) / (⟪x, s'.unit⟫_ℝ - ⟪x, s.unit⟫_ℝ)) • x, M.normal.unit⟫_ℝ = 0 := by
    rw [real_inner_smul_left, hx, mul_zero]
  have h1 := h.inner_add_inner_eq_zero hc hy hv u₁
  rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub,
    div_mul_cancel₀ _ (sub_ne_zero.mpr hne), add_sub_cancel, h.inner_eq_neg_inner hc hv] at h1
  exact hE (by linarith)

/-!

## C. The law of reflection

-/

/-- The law of reflection, derived from the boundary condition. If the incident field along the
mirror is not constant, the outgoing wave travels in the reflected direction. Its direction must
differ from the incident direction, since a wave travelling with the incident wave and
cancelling it also meets the boundary condition. -/
lemma SatisfiesBoundaryCondition.eq_reflectDirection
    (h : M.SatisfiesBoundaryCondition (planeWave E₀ c s + planeWave E₁ c s')) (hc : c ≠ 0)
    {v : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) {u₁ u₂ : ℝ}
    (hE : ⟪E₀ u₁, basis.repr v⟫_ℝ ≠ ⟪E₀ u₂, basis.repr v⟫_ℝ) (hs : s' ≠ s) :
    s' = M.reflectDirection s :=
  (M.eq_or_eq_reflectDirection fun _ hx => h.inner_direction_eq hc hv hE hx).resolve_left hs

/-- The law of reflection for the plane waves of two electromagnetic potentials in vacuum, when
their total electric field meets the boundary condition. As in
`SatisfiesBoundaryCondition.eq_reflectDirection`, the incident field along the mirror is not
constant and the outgoing wave does not travel in the incident direction. -/
lemma SatisfiesBoundaryCondition.eq_reflectDirection_of_isPlaneWave {𝓕 : FreeSpace}
    {A A' : ElectromagneticPotential d} (P : A.IsPlaneWave 𝓕 s) (P' : A'.IsPlaneWave 𝓕 s')
    (h : M.SatisfiesBoundaryCondition (A.electricField 𝓕.c + A'.electricField 𝓕.c))
    {v : Space d} (hv : ⟪v, M.normal.unit⟫_ℝ = 0) {u₁ u₂ : ℝ}
    (hE : ⟪P.electricFunction u₁, basis.repr v⟫_ℝ ≠ ⟪P.electricFunction u₂, basis.repr v⟫_ℝ)
    (hs : s' ≠ s) : s' = M.reflectDirection s := by
  rw [funext₂ P.electricField_eq_electricFunction,
    funext₂ P'.electricField_eq_electricFunction] at h
  exact eq_reflectDirection (E₀ := P.electricFunction) (E₁ := P'.electricFunction) h
    𝓕.c.val_ne_zero hv hE hs

/-!

## D. The electric field of the reflected wave

-/

/-- The boundary condition fixes the electric field of the reflected wave. Suppose the incident
wave does not travel parallel to the mirror, and both it and a wave in the reflected direction
are transverse. The boundary condition fixes the components of the reflected field along the
mirror, and transversality then fixes its component along the normal. -/
lemma SatisfiesBoundaryCondition.eq_reflectedElectricFunction
    (h : M.SatisfiesBoundaryCondition
      (planeWave E₀ c s + planeWave E₁ c (M.reflectDirection s))) (hc : c ≠ 0)
    (hs : ⟪s.unit, M.normal.unit⟫_ℝ ≠ 0) (hE₀ : ∀ u, ⟪E₀ u, basis.repr s.unit⟫_ℝ = 0)
    (hE₁ : ∀ u, ⟪E₁ u, basis.repr (M.reflectDirection s).unit⟫_ℝ = 0) :
    E₁ = M.reflectedElectricFunction E₀ := by
  funext u
  have hR := M.satisfiesBoundaryCondition_planeWave_add_reflectedPlaneWave E₀ c s
  rw [reflectedPlaneWave_eq] at hR
  have hrepr (v : Space d) (E : EuclideanSpace ℝ (Fin d)) :
      ⟪v, basis.repr.symm E⟫_ℝ = ⟪E, basis.repr v⟫_ℝ := by
    rw [← LinearIsometryEquiv.inner_map_map basis.repr, LinearIsometryEquiv.apply_symm_apply,
      real_inner_comm]
  have hd := M.sub_eq_inner_smul_normal (x := basis.repr.symm (E₁ u))
    (y := basis.repr.symm (M.reflectedElectricFunction E₀ u)) fun v hv => by
      rw [hrepr, hrepr, h.inner_eq_neg_inner hc hv, hR.inner_eq_neg_inner hc hv]
  have ht := congrArg (fun w => ⟪(M.reflectDirection s).unit, w⟫_ℝ) hd
  simp only [inner_sub_right, hrepr, hE₁, inner_reflectedElectricFunction_reflectDirection, hE₀,
    real_inner_smul_right, inner_reflectDirection_normal, neg_zero, sub_zero] at ht
  rw [(mul_eq_zero.mp ht.symm).resolve_right (neg_ne_zero.mpr hs), zero_smul] at hd
  exact basis.repr.symm.injective (sub_eq_zero.mp hd)

/-!

## E. The magnetic field on the mirror

The boundary condition on the electric field also constrains the magnetic field, through
Faraday's law. We use `ElectromagneticPotential.magneticFluxThrough`, the magnetic flux through
the parallelogram with edges `v` and `w`. With `v` and `w` along the mirror, in three dimensions
it is `B · (v × w)`, which measures the normal component of the magnetic field on the mirror.
Faraday's law relates its rate of change to derivatives of the electric field along the mirror,
which vanish by `SatisfiesBoundaryCondition.inner_fderiv_eq_zero` from section A.

-/

/-- Faraday's law at the mirror. Suppose the electric field of an electromagnetic potential
meets the boundary condition, and take two directions `v` and `w` along the mirror. At a point of
the mirror, the magnetic flux through the parallelogram with edges `v` and `w` does not change in
time. -/
lemma SatisfiesBoundaryCondition.time_deriv_magneticFluxThrough_eq_zero
    {c : SpeedOfLight} {A : ElectromagneticPotential d} (hA : ContDiff ℝ 2 A)
    (h : M.SatisfiesBoundaryCondition (A.electricField c)) (t : Time)
    {x : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0) {v w : Space d}
    (hv : ⟪v, M.normal.unit⟫_ℝ = 0) (hw : ⟪w, M.normal.unit⟫_ℝ = 0) :
    ∂ₜ (A.magneticFluxThrough c v w · x) t = 0 := by
  have hE : Differentiable ℝ (A.electricField c t) := by fun_prop
  rw [ElectromagneticPotential.time_deriv_magneticFluxThrough hA,
    h.inner_fderiv_eq_zero t hE hx hv hw, h.inner_fderiv_eq_zero t hE hx hw hv, sub_zero]

/-- Suppose the electric field of an electromagnetic potential meets the boundary condition, and
take two directions `v` and `w` along the mirror. If the magnetic flux through the parallelogram
with edges `v` and `w` vanishes at a point of the mirror at one time, for example before a wave
arrives, it vanishes there at all times. In three dimensions this flux is `B · (v × w)`. So this
gives the boundary condition that the normal component of the magnetic field vanishes on a
perfect conductor (Jackson, section 8.1). -/
lemma SatisfiesBoundaryCondition.magneticFluxThrough_eq_zero_of_eq_zero
    {c : SpeedOfLight} {A : ElectromagneticPotential d} (hA : ContDiff ℝ 2 A)
    (h : M.SatisfiesBoundaryCondition (A.electricField c))
    {x : Space d} (hx : ⟪x, M.normal.unit⟫_ℝ = 0) {v w : Space d}
    (hv : ⟪v, M.normal.unit⟫_ℝ = 0) (hw : ⟪w, M.normal.unit⟫_ℝ = 0) {t₀ : Time}
    (h₀ : A.magneticFluxThrough c v w t₀ x = 0) (t : Time) :
    A.magneticFluxThrough c v w t x = 0 := by
  rw [← h₀]
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ)
    (ElectromagneticPotential.magneticFluxThrough_differentiable_time hA v w x) (fun t' => ?_)
    t t₀
  ext p
  rw [p.eq_one_smul, map_smul, ← Time.deriv_eq,
    h.time_deriv_magneticFluxThrough_eq_zero hA t' hx hv hw, smul_zero, _root_.zero_apply]

end PlaneMirror

end Electromagnetism
