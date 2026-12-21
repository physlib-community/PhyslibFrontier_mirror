/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Electromagnetism.Vacuum.IsPlaneWave
public import PhyslibFrontier.SpaceAndTime.Space.Direction
/-!

# Plane mirrors

## i. Overview

A plane mirror is a flat, perfectly conducting surface. We take it to be the plane through the
origin perpendicular to a unit normal. Inside a perfect conductor the electric field
vanishes. Faraday's law then forces the component of the electric field along the surface of
the conductor to vanish on it. Here we take this boundary condition as given; deriving it
from Maxwell's equations is left for later work.

In this module we show how a plane mirror reflects a plane wave in `d` dimensions.
The reflected wave travels in the mirror image of the incident direction. Its normal
component is reversed and its components along the mirror are kept, which is the law of
reflection: the angle of reflection equals the angle of incidence. The electric field of
the reflected wave is the mirror image of the incident field with its sign flipped.

On the mirror the incident and reflected waves have the same phase. Their total electric
field therefore has no component along the mirror, which is the boundary condition at a
perfect conductor. For the plane waves of `ElectromagneticPotential.IsPlaneWave` this is
`PlaneMirror.inner_electricField_add_reflectedPlaneWave_eq_zero`.

The converse, that the boundary condition determines the reflected wave, is shown in
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.SatisfiesBoundaryCondition`.

The reflection in the mirror leaves time unchanged and keeps distances in space. So it keeps the
spacetime interval, and is an (improper) Lorentz transformation. It is used in
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.ImagePotential` to take the mirror image
of an electromagnetic potential.

## ii. Key results

- `PlaneMirror` : a flat mirror, given by its unit normal.
- `PlaneMirror.plane` : the plane of the mirror.
- `PlaneMirror.reflect` : the mirror image of a point of space.
- `PlaneMirror.lorentzReflection` : the reflection in the mirror as a Lorentz transformation.
- `PlaneMirror.reflectDirection` : the direction of the reflected wave.
- `PlaneMirror.law_of_reflection` : the law of reflection.
- `PlaneMirror.reflectedElectricFunction` : the electric field profile of the reflected wave.
- `PlaneMirror.reflectedPlaneWave` : the electric field of the reflected wave.
- `PlaneMirror.inner_planeWave_add_reflectedPlaneWave_eq_zero` : on the mirror the total
  electric field has no component along the mirror.
- `PlaneMirror.inner_electricField_add_reflectedPlaneWave_eq_zero` : the same for the plane
  waves of `ElectromagneticPotential.IsPlaneWave`.
- `PlaneMirror.normalX` : the mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of a point
  `x`. It is perpendicular to the direction of travel of Physlib's harmonic wave
  `ElectromagneticPotential.harmonicWaveX`.

## iii. Table of contents

- A. The plane mirror
- B. Mirror images of points
  - B.1. The reflection as a Lorentz transformation
- C. The law of reflection
- D. The reflected wave
- E. The boundary condition on the mirror
  - E.1. Plane waves of an electromagnetic potential
- F. The mirror at `x 0 = 0`

## iv. References

* J. D. Jackson, Classical Electrodynamics, 3rd ed., section 7.3 (law of reflection from the
  matching of phases on the surface) and section 8.1 (fields at the surface of a perfect
  conductor). [ref: jackson1999classical]

-/

@[expose] public section

namespace Electromagnetism

open Space ClassicalMechanics
open scoped InnerProductSpace

/-!

## A. The plane mirror

-/

/-- A flat, perfectly conducting mirror in `d`-dimensional space. It is the plane through the
origin perpendicular to its unit normal. -/
structure PlaneMirror (d : ℕ) where
  /-- The unit normal to the mirror. -/
  normal : Direction d

namespace PlaneMirror

variable {d : ℕ} (M : PlaneMirror d)

/-- The plane of the mirror: the points of space with no component along its normal. The mirror
passes through the origin, so these are also the directions lying in the mirror. -/
noncomputable def plane : Submodule ℝ (Space d) := (ℝ ∙ M.normal.unit)ᗮ

lemma mem_plane_iff {x : Space d} : x ∈ M.plane ↔ ⟪x, M.normal.unit⟫_ℝ = 0 :=
  Submodule.mem_orthogonal_singleton_iff_inner_left

/-- The directions perpendicular to the plane of the mirror are the multiples of its normal. -/
lemma orthogonal_plane : M.planeᗮ = ℝ ∙ M.normal.unit :=
  Submodule.orthogonal_orthogonal _

/-!

## B. Mirror images of points

-/

/-- The mirror image of a point of space, the reflection in the plane of the mirror. Its
component along the normal of the mirror is reversed, and its components along the mirror are
kept. -/
noncomputable def reflect : Space d ≃ₗᵢ[ℝ] Space d :=
  M.plane.reflection

lemma reflect_apply (x : Space d) :
    M.reflect x = x - (2 * ⟪x, M.normal.unit⟫_ℝ) • M.normal.unit := by
  simp only [reflect, plane]
  rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_apply,
    Submodule.starProjection_unit_singleton ℝ M.normal.norm, real_inner_comm]
  module

/-- Reflection reverses the component along the normal of the mirror. -/
lemma inner_reflect_normal (x : Space d) :
    ⟪M.reflect x, M.normal.unit⟫_ℝ = -⟪x, M.normal.unit⟫_ℝ := by
  rw [reflect_apply, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    M.normal.norm, one_pow]
  ring

/-- Reflection keeps the component along any direction lying in the mirror. -/
lemma inner_reflect_of_mem_plane {v : Space d} (hv : v ∈ M.plane) (x : Space d) :
    ⟪v, M.reflect x⟫_ℝ = ⟪v, x⟫_ℝ := by
  rw [reflect_apply, inner_sub_right, real_inner_smul_right, M.mem_plane_iff.mp hv]
  ring

/-- Reflecting twice in the same mirror gives back the original point. -/
lemma reflect_reflect (x : Space d) : M.reflect (M.reflect x) = x :=
  Submodule.reflection_reflection _ x

/-- Two points whose components along the mirror agree differ only along its normal. -/
lemma sub_eq_inner_smul_normal {x y : Space d} (h : ∀ v ∈ M.plane, ⟪v, x⟫_ℝ = ⟪v, y⟫_ℝ) :
    x - y = ⟪x - y, M.normal.unit⟫_ℝ • M.normal.unit := by
  have hxy : x - y ∈ M.planeᗮ := fun v hv => by rw [inner_sub_right, h v hv, sub_self]
  rw [orthogonal_plane] at hxy
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hxy
  rw [← ha, real_inner_smul_left, real_inner_self_eq_norm_sq, M.normal.norm, one_pow, mul_one]

/-- The components of the mirror image of a point, from the mirror images of the basis vectors:
the matrix of the reflection acting on the components of the point. -/
lemma reflect_apply_eq_sum (x : Space d) (i : Fin d) :
    M.reflect x i = ∑ j, M.reflect (basis j) i * x j := by
  conv_lhs => rw [← basis.sum_repr x, map_sum]
  rw [Space.sum_apply]
  simp [basis_repr_apply, mul_comm]

/-!

### B.1. The reflection as a Lorentz transformation

The reflection in the mirror leaves time unchanged and keeps distances in space. So it keeps the
spacetime interval, and is an improper Lorentz transformation of spacetime. This lets Physlib's
results on Lorentz transformations of the electromagnetic potential be used for mirror images.

-/

/-- The reflection in the mirror as a Lorentz transformation. It leaves the time coordinate
unchanged and reflects space in the mirror. Its spatial block is the matrix of `reflect` in the
standard basis of space. -/
noncomputable def lorentzReflection : LorentzGroup d :=
  ⟨Matrix.fromBlocks 1 0 0 (LinearMap.toMatrix basis.toBasis basis.toBasis M.reflect.toLinearMap),
    by
    rw [LorentzGroup.mem_iff_dual_mul_self]
    have h := M.reflect.toMatrix_mem_unitaryGroup basis basis
    rw [← Matrix.orthogonalGroup, Matrix.mem_orthogonalGroup_iff'] at h
    simp [minkowskiMatrix.dual, minkowskiMatrix.as_block, Matrix.fromBlocks_transpose,
      Matrix.fromBlocks_multiply, h]⟩

@[simp]
lemma lorentzReflection_inl_inl : M.lorentzReflection.1 (Sum.inl 0) (Sum.inl 0) = 1 := by
  simp [lorentzReflection]

@[simp]
lemma lorentzReflection_inl_inr (j : Fin d) :
    M.lorentzReflection.1 (Sum.inl 0) (Sum.inr j) = 0 := by
  simp [lorentzReflection]

@[simp]
lemma lorentzReflection_inr_inl (i : Fin d) :
    M.lorentzReflection.1 (Sum.inr i) (Sum.inl 0) = 0 := by
  simp [lorentzReflection]

@[simp]
lemma lorentzReflection_inr_inr (i j : Fin d) :
    M.lorentzReflection.1 (Sum.inr i) (Sum.inr j) = M.reflect (basis j) i := by
  simp [lorentzReflection, LinearMap.toMatrix_apply, basis_repr_apply]

/-- The Lorentz reflection takes the event at time `t` and point `x` to the event at the same
time and the mirror image of `x`. -/
lemma lorentzReflection_smul (c : SpeedOfLight) (t : Time) (x : Space d) :
    M.lorentzReflection • (SpaceTime.toTimeAndSpace c).symm (t, x) =
      (SpaceTime.toTimeAndSpace c).symm (t, M.reflect x) := by
  funext μ
  rw [Lorentz.Vector.smul_eq_sum]
  match μ with
  | Sum.inl 0 => simp [Fintype.sum_sum_type]
  | Sum.inr i =>
    simp only [Fintype.sum_sum_type, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, lorentzReflection_inr_inl, lorentzReflection_inr_inr, zero_mul,
      zero_add, SpaceTime.toTimeAndSpace_symm_apply_inr, M.reflect_apply_eq_sum x i]

/-- Reflecting twice gives back the original event, so the inverse of the Lorentz reflection
also takes an event to the event at the same time and the mirror image point. -/
lemma lorentzReflection_inv_smul (c : SpeedOfLight) (t : Time) (x : Space d) :
    M.lorentzReflection⁻¹ • (SpaceTime.toTimeAndSpace c).symm (t, x) =
      (SpaceTime.toTimeAndSpace c).symm (t, M.reflect x) := by
  rw [inv_smul_eq_iff, lorentzReflection_smul, reflect_reflect]

/-!

## C. The law of reflection

-/

/-- The direction of the wave reflected by the mirror, the mirror image of the direction of
the incident wave. -/
noncomputable def reflectDirection (s : Direction d) : Direction d where
  unit := M.reflect s.unit
  norm := by rw [LinearIsometryEquiv.norm_map, s.norm]

lemma reflectDirection_unit (s : Direction d) :
    (M.reflectDirection s).unit = M.reflect s.unit := rfl

/-- The reflected direction makes the same angle with the mirror as the incident direction,
on the other side of the normal: its component along the normal is reversed. -/
lemma inner_reflectDirection_normal (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ :=
  M.inner_reflect_normal s.unit

/-- The reflected direction lies in the plane of incidence: its component along the mirror is
that of the incident direction. -/
lemma reflectDirection_sub_inner_normal (s : Direction d) :
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit := by
  rw [inner_reflectDirection_normal, reflectDirection_unit, reflect_apply]
  module

/-- The law of reflection. The component of the reflected direction along the normal is
reversed, and its component along the mirror is kept. So the angle of reflection equals the
angle of incidence, and the reflected direction lies in the plane of incidence. Jackson,
section 7.3, derives it from the matching of phases on the surface. That derivation is carried
out in `SatisfiesBoundaryCondition.eq_reflectDirection`. -/
lemma law_of_reflection (s : Direction d) :
    ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ = -⟪s.unit, M.normal.unit⟫_ℝ ∧
    (M.reflectDirection s).unit - ⟪(M.reflectDirection s).unit, M.normal.unit⟫_ℝ •
      M.normal.unit = s.unit - ⟪s.unit, M.normal.unit⟫_ℝ • M.normal.unit :=
  ⟨M.inner_reflectDirection_normal s, M.reflectDirection_sub_inner_normal s⟩

/-- Two directions whose components along the mirror agree are either equal or mirror images of
each other. -/
lemma eq_or_eq_reflectDirection {s s' : Direction d}
    (h : ∀ x ∈ M.plane, ⟪x, s'.unit⟫_ℝ = ⟪x, s.unit⟫_ℝ) :
    s' = s ∨ s' = M.reflectDirection s := by
  have hd := M.sub_eq_inner_smul_normal h
  set a := ⟪s'.unit - s.unit, M.normal.unit⟫_ℝ
  have hs' : s'.unit = s.unit + a • M.normal.unit := by rw [← hd, add_sub_cancel]
  have hn := norm_add_sq_real s.unit (a • M.normal.unit)
  rw [← hs', s'.norm, s.norm, norm_smul, M.normal.norm, real_inner_smul_right, mul_one,
    Real.norm_eq_abs, sq_abs] at hn
  have ha : a * (a + 2 * ⟪s.unit, M.normal.unit⟫_ℝ) = 0 := by linarith
  refine (mul_eq_zero.mp ha).imp (fun h0 => Direction.ext ?_) (fun h0 => Direction.ext ?_)
  · rw [hs', h0, zero_smul, add_zero]
  · rw [hs', eq_neg_of_add_eq_zero_left h0, reflectDirection_unit, reflect_apply, neg_smul,
      sub_eq_add_neg]

/-- On the mirror, a plane wave travelling in the reflected direction has the same phase as
one travelling in the incident direction. -/
lemma planeWave_reflectDirection_of_mem_plane (f₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Direction d) (t : Time) {x : Space d} (hx : x ∈ M.plane) :
    planeWave f₀ c (M.reflectDirection s) t x = planeWave f₀ c s t x := by
  rw [planeWave_eq, planeWave_eq, reflectDirection_unit, M.inner_reflect_of_mem_plane hx]

/-!

## D. The reflected wave

-/

/-- The mirror image of an electric field vector. Field vectors and points of space are
identified through the standard basis of space. -/
noncomputable def reflectField : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
  basis.repr.symm.trans (M.reflect.trans basis.repr)

lemma reflectField_apply (E : EuclideanSpace ℝ (Fin d)) :
    M.reflectField E = basis.repr (M.reflect (basis.repr.symm E)) := rfl

/-- The components of the mirror image of a field vector, from the mirror images of the basis
vectors. -/
lemma reflectField_apply_eq_sum (E : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    M.reflectField E i = ∑ j, M.reflect (basis j) i * E j := by
  rw [reflectField_apply, basis_repr_apply, reflect_apply_eq_sum]
  rfl

/-- The electric field profile of the wave reflected by the mirror. It is the mirror image of
the incident profile with its sign flipped, so the components along the mirror change sign
and the component along the normal is kept. -/
noncomputable def reflectedElectricFunction (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) :
    ℝ → EuclideanSpace ℝ (Fin d) :=
  fun u => -M.reflectField (E₀ u)

lemma reflectedElectricFunction_apply (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (u : ℝ) :
    M.reflectedElectricFunction E₀ u = -M.reflectField (E₀ u) := rfl

/-- The electric field of the wave reflected by the mirror, when the incident plane wave has
electric field profile `E₀`, speed `c` and direction `s`. -/
noncomputable def reflectedPlaneWave (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ)
    (s : Direction d) : Time → Space d → EuclideanSpace ℝ (Fin d) :=
  planeWave (M.reflectedElectricFunction E₀) c (M.reflectDirection s)

lemma reflectedPlaneWave_eq (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) (c : ℝ) (s : Direction d) :
    M.reflectedPlaneWave E₀ c s =
      planeWave (M.reflectedElectricFunction E₀) c (M.reflectDirection s) := rfl

/-- The reflected wave is transverse whenever the incident wave is. The component of the
reflected field along its direction of travel is minus the component of the incident field
along the incident direction. -/
lemma inner_reflectedElectricFunction_reflectDirection (E₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (s : Direction d) (u : ℝ) :
    ⟪M.reflectedElectricFunction E₀ u, basis.repr (M.reflectDirection s).unit⟫_ℝ =
      -⟪E₀ u, basis.repr s.unit⟫_ℝ := by
  rw [reflectedElectricFunction_apply, reflectField_apply, reflectDirection_unit,
    inner_neg_left, LinearIsometryEquiv.inner_map_map, LinearIsometryEquiv.inner_map_map,
    ← LinearIsometryEquiv.inner_map_map basis.repr, LinearIsometryEquiv.apply_symm_apply]

/-!

## E. The boundary condition on the mirror

-/

/-- On the mirror, the total electric field of an incident plane wave and its reflected wave
has no component along the mirror. This is the boundary condition at the surface of a perfect
conductor, Jackson, section 8.1. -/
lemma inner_planeWave_add_reflectedPlaneWave_eq_zero (E₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (c : ℝ) (s : Direction d) (t : Time) {x : Space d} (hx : x ∈ M.plane) {v : Space d}
    (hv : v ∈ M.plane) :
    ⟪planeWave E₀ c s t x + M.reflectedPlaneWave E₀ c s t x, basis.repr v⟫_ℝ = 0 := by
  rw [reflectedPlaneWave_eq, M.planeWave_reflectDirection_of_mem_plane _ _ _ _ hx,
    planeWave_eq, planeWave_eq, reflectedElectricFunction_apply, reflectField_apply,
    ← sub_eq_add_neg, ← LinearIsometryEquiv.apply_symm_apply basis.repr (E₀ _),
    LinearIsometryEquiv.symm_apply_apply, ← map_sub, LinearIsometryEquiv.inner_map_map,
    real_inner_comm, inner_sub_right, M.inner_reflect_of_mem_plane hv, sub_self]

/-!

### E.1. Plane waves of an electromagnetic potential

-/

/-- For an electromagnetic plane wave travelling in vacuum, the total electric field of the
wave and its reflection from the mirror has no component along the mirror, on the mirror. -/
lemma inner_electricField_add_reflectedPlaneWave_eq_zero {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d} (P : A.IsPlaneWave 𝓕 s) (t : Time)
    {x : Space d} (hx : x ∈ M.plane) {v : Space d} (hv : v ∈ M.plane) :
    ⟪A.electricField 𝓕.c t x + M.reflectedPlaneWave P.electricFunction 𝓕.c s t x,
      basis.repr v⟫_ℝ = 0 := by
  rw [P.electricField_eq_electricFunction]
  exact M.inner_planeWave_add_reflectedPlaneWave_eq_zero P.electricFunction 𝓕.c s t hx hv

/-!

## F. The mirror at `x 0 = 0`

Physlib's harmonic wave `ElectromagneticPotential.harmonicWaveX` travels along the `x`-axis. The
`x`-coordinate of a point `x` is `x 0`. The mirror at `x 0 = 0` reflects the wave straight back.

-/

/-- The plane mirror at `x 0 = 0`, where `x 0` is the `x`-coordinate of a point `x`. Its normal
is along the `x`-axis. -/
noncomputable def normalX : PlaneMirror d.succ := ⟨⟨basis 0, by simp⟩⟩

lemma normalX_normal_unit : (normalX (d := d)).normal.unit = basis 0 := rfl

/-- The mirror at `x 0 = 0` reverses the `x`-coordinate `x 0` of a point. -/
lemma normalX_reflect_apply_zero (x : Space d.succ) : normalX.reflect x 0 = -x 0 := by
  simp [reflect_apply, normalX_normal_unit]
  ring

/-- The mirror at `x 0 = 0` keeps the coordinates `x i.succ` of a point along the mirror. -/
lemma normalX_reflect_apply_succ (x : Space d.succ) (i : Fin d) :
    normalX.reflect x i.succ = x i.succ := by
  simp [reflect_apply, normalX_normal_unit, basis_apply, (Fin.succ_ne_zero i).symm]

/-- The mirror at `x 0 = 0` reverses the `x`-component `E 0` of a field vector. -/
lemma normalX_reflectField_apply_zero (E : EuclideanSpace ℝ (Fin d.succ)) :
    normalX.reflectField E 0 = -E 0 := by
  rw [reflectField_apply, basis_repr_apply, normalX_reflect_apply_zero, basis_repr_symm_apply]

/-- The mirror at `x 0 = 0` keeps the components `E i.succ` of a field vector along the
mirror. -/
lemma normalX_reflectField_apply_succ (E : EuclideanSpace ℝ (Fin d.succ)) (i : Fin d) :
    normalX.reflectField E i.succ = E i.succ := by
  rw [reflectField_apply, basis_repr_apply, normalX_reflect_apply_succ, basis_repr_symm_apply]

end PlaneMirror

end Electromagnetism
