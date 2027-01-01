/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.SatisfiesBoundaryCondition
/-!

# Parabolic mirrors

## i. Overview

A parabolic mirror is a perfectly conducting paraboloid of revolution. We place its vertex at the
origin. Its axis is a direction `a` and its focal length is `f`. The focus is the point `f • a`.

We treat reflection in the tangent-plane approximation of geometric optics. At each point of the
surface the mirror acts as the plane mirror tangent to it there. This approximation is assumed,
not derived from Maxwell's equations, and it neglects diffraction. The law of reflection at the
tangent plane does follow from the boundary condition at a perfect conductor.

Light arriving parallel to the axis is then reflected exactly towards the focus, from every point
of the mirror. All these rays also have the same path length from an incoming wavefront to the
focus. So they arrive at the focus in phase.

## ii. Key results

- `ParabolicMirror` : a parabolic mirror, given by its axis and focal length.
- `ParabolicMirror.mem_surface_iff_norm_sub_focus` : the focus-directrix property.
- `ParabolicMirror.tangentMirror` : the plane mirror tangent to the surface at a point.
- `ParabolicMirror.add_norm_smul_reflectDirection` : a ray parallel to the axis is reflected
  through the focus.
- `ParabolicMirror.unit_eq_of_satisfiesBoundaryCondition` : the same for the reflected wave,
  derived from the boundary condition.
- `ParabolicMirror.sub_add_norm_focus_sub` : all rays have the same path length to the focus.

## iii. Table of contents

- A. The mirror, its surface and its focus
- B. The tangent plane
- C. Reflection towards the focus
- D. Path length and phase

## iv. References

* Wikipedia contributors, Parabolic reflector, section Theory.
  <https://en.wikipedia.org/wiki/Parabolic_reflector#Theory>.
  [ref: wikipedia_parabolic_reflector]

-/

@[expose] public section

namespace Electromagnetism

open Space ClassicalMechanics
open scoped InnerProductSpace

/-!

## A. The mirror, its surface and its focus

-/

/-- A perfectly conducting paraboloid of revolution in `d`-dimensional space, with its vertex at
the origin. -/
structure ParabolicMirror (d : ℕ) where
  /-- The axis of the parabolic mirror, pointing from the vertex towards the focus. -/
  axis : Direction d
  /-- The distance from the vertex of the parabolic mirror to its focus. -/
  focalLength : ℝ
  /-- The focal length of the parabolic mirror is positive. -/
  focalLength_pos : 0 < focalLength

namespace ParabolicMirror

variable {d : ℕ} (P : ParabolicMirror d)

/-- The surface of a parabolic mirror. The squared distance of each of its points from the
mirror's axis is four times the focal length times the point's height along the axis. -/
def surface : Set (Space d) :=
  {p | ‖p‖ ^ 2 - ⟪p, P.axis.unit⟫_ℝ ^ 2 = 4 * P.focalLength * ⟪p, P.axis.unit⟫_ℝ}

lemma mem_surface_iff {p : Space d} : p ∈ P.surface ↔
    ‖p‖ ^ 2 - ⟪p, P.axis.unit⟫_ℝ ^ 2 = 4 * P.focalLength * ⟪p, P.axis.unit⟫_ℝ := Iff.rfl

/-- The vertex of a parabolic mirror lies on its surface. -/
lemma zero_mem_surface : (0 : Space d) ∈ P.surface := by
  simp [mem_surface_iff]

/-- The focus of a parabolic mirror, on its axis at the focal length from the vertex. -/
noncomputable def focus : Space d := P.focalLength • P.axis.unit

lemma focus_def : P.focus = P.focalLength • P.axis.unit := rfl

/-- No point of a parabolic mirror lies below its vertex. -/
lemma inner_axis_nonneg {p : Space d} (hp : p ∈ P.surface) : 0 ≤ ⟪p, P.axis.unit⟫_ℝ := by
  have h := abs_real_inner_le_norm p P.axis.unit
  rw [P.axis.norm, mul_one] at h
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at h2
  rw [mem_surface_iff] at hp
  exact nonneg_of_mul_nonneg_right (by linarith : 0 ≤ 4 * P.focalLength * ⟪p, P.axis.unit⟫_ℝ)
    (mul_pos four_pos P.focalLength_pos)

/-- A point lies on the parabolic mirror exactly when its distance to the focus equals its height
along the axis plus the focal length. -/
lemma mem_surface_iff_norm_sub_focus {p : Space d} :
    p ∈ P.surface ↔ ‖p - P.focus‖ = ⟪p, P.axis.unit⟫_ℝ + P.focalLength := by
  have hsq : ‖p - P.focus‖ ^ 2 =
      ‖p‖ ^ 2 - 2 * P.focalLength * ⟪p, P.axis.unit⟫_ℝ + P.focalLength ^ 2 := by
    rw [focus_def, norm_sub_sq_real, real_inner_smul_right, norm_smul, P.axis.norm, mul_one,
      Real.norm_eq_abs, sq_abs]
    ring
  constructor
  · intro hp
    have h0 := add_nonneg (P.inner_axis_nonneg hp) P.focalLength_pos.le
    rw [mem_surface_iff] at hp
    rw [← sq_eq_sq₀ (norm_nonneg _) h0, hsq]
    linear_combination hp
  · intro h
    rw [h] at hsq
    rw [mem_surface_iff]
    linear_combination -hsq

lemma norm_focus_sub_pos {p : Space d} (hp : p ∈ P.surface) : 0 < ‖P.focus - p‖ := by
  rw [norm_sub_rev, P.mem_surface_iff_norm_sub_focus.mp hp]
  exact add_pos_of_nonneg_of_pos (P.inner_axis_nonneg hp) P.focalLength_pos

/-!

## B. The tangent plane

-/

/-- A vector normal to the surface of a parabolic mirror at the point `p` of that surface. -/
noncomputable def normalVector (p : Space d) : Space d :=
  p - (⟪p, P.axis.unit⟫_ℝ + 2 * P.focalLength) • P.axis.unit

lemma normalVector_def (p : Space d) :
    P.normalVector p = p - (⟪p, P.axis.unit⟫_ℝ + 2 * P.focalLength) • P.axis.unit := rfl

lemma inner_normalVector_axis (p : Space d) :
    ⟪P.normalVector p, P.axis.unit⟫_ℝ = -(2 * P.focalLength) := by
  rw [normalVector_def, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    P.axis.norm]
  ring

lemma normalVector_ne_zero (p : Space d) : P.normalVector p ≠ 0 := by
  intro h
  have h' := P.inner_normalVector_axis p
  rw [h, inner_zero_left] at h'
  linarith [P.focalLength_pos]

/-- The plane mirror parallel to the tangent plane of a parabolic mirror's surface at the point
`p`. Like every `PlaneMirror` it passes through the origin, and the tangent plane is its translate
by `p`. -/
noncomputable def tangentMirror (p : Space d) : PlaneMirror d where
  normal := ⟨‖P.normalVector p‖⁻¹ • P.normalVector p,
    norm_smul_inv_norm (P.normalVector_ne_zero p)⟩

lemma tangentMirror_normal_unit (p : Space d) :
    (P.tangentMirror p).normal.unit = ‖P.normalVector p‖⁻¹ • P.normalVector p := rfl

lemma mem_tangentMirror_plane_iff {p v : Space d} :
    v ∈ (P.tangentMirror p).plane ↔ ⟪v, P.normalVector p⟫_ℝ = 0 := by
  rw [PlaneMirror.mem_plane_iff, tangentMirror_normal_unit, real_inner_smul_right,
    mul_eq_zero, or_iff_right (inv_ne_zero (norm_ne_zero_iff.mpr (P.normalVector_ne_zero p)))]

/-- The velocity of any curve on the surface of a parabolic mirror lies in the tangent plane of
the surface at the curve's position. -/
lemma mem_tangentMirror_plane_of_hasDerivAt {γ : ℝ → Space d} {v : Space d} {τ : ℝ}
    (hγ : ∀ τ', γ τ' ∈ P.surface) (hv : HasDerivAt γ v τ) :
    v ∈ (P.tangentMirror (γ τ)).plane := by
  have hz := hv.inner ℝ (hasDerivAt_const τ P.axis.unit)
  have h := (hv.norm_sq.sub (hz.pow 2)).sub (hz.const_mul (4 * P.focalLength))
  have h0 : (fun τ' => ‖γ τ'‖ ^ 2 - ⟪γ τ', P.axis.unit⟫_ℝ ^ 2 -
      4 * P.focalLength * ⟪γ τ', P.axis.unit⟫_ℝ) = fun _ => 0 :=
    funext fun τ' => sub_eq_zero.mpr (hγ τ')
  have hd := h.unique (h0 ▸ hasDerivAt_const τ (0 : ℝ))
  rw [inner_zero_right, zero_add] at hd
  rw [mem_tangentMirror_plane_iff, normalVector_def, inner_sub_right, real_inner_smul_right,
    real_inner_comm (γ τ) v]
  push_cast at hd
  linear_combination hd / 2

/-!

## C. Reflection towards the focus

-/

/-- The direction of light arriving at a parabolic mirror parallel to its axis. -/
noncomputable def incidentDirection : Direction d where
  unit := -P.axis.unit
  norm := by rw [norm_neg, P.axis.norm]

lemma incidentDirection_unit : P.incidentDirection.unit = -P.axis.unit := rfl

/-- Light arriving parallel to the axis of a parabolic mirror is reflected at each point of the
mirror in the direction of its focus. -/
lemma reflectDirection_tangentMirror_unit {p : Space d} (hp : p ∈ P.surface) :
    ((P.tangentMirror p).reflectDirection P.incidentDirection).unit =
      ‖P.focus - p‖⁻¹ • (P.focus - p) := by
  have hr := P.norm_focus_sub_pos hp
  rw [norm_sub_rev] at hr ⊢
  have hf := P.focalLength_pos
  have hN : 2 * ⟪-P.axis.unit, ‖P.normalVector p‖⁻¹ • P.normalVector p⟫_ℝ *
      ‖P.normalVector p‖⁻¹ = ‖p - P.focus‖⁻¹ := by
    rw [real_inner_smul_right, inner_neg_left, real_inner_comm, inner_normalVector_axis,
      neg_neg]
    calc 2 * (‖P.normalVector p‖⁻¹ * (2 * P.focalLength)) * ‖P.normalVector p‖⁻¹
        = 4 * P.focalLength / ‖P.normalVector p‖ ^ 2 := by ring
      _ = ‖p - P.focus‖⁻¹ := by
        have hsq : ‖P.normalVector p‖ ^ 2 = 4 * P.focalLength * ‖p - P.focus‖ := by
          rw [P.mem_surface_iff_norm_sub_focus.mp hp, normalVector_def, norm_sub_sq_real,
            real_inner_smul_right, norm_smul, P.axis.norm, mul_one, Real.norm_eq_abs, sq_abs]
          rw [mem_surface_iff] at hp
          linear_combination hp
        rw [hsq]
        field_simp
  rw [PlaneMirror.reflectDirection_unit, PlaneMirror.reflect_apply, incidentDirection_unit,
    tangentMirror_normal_unit, smul_smul, hN, normalVector_def,
    P.mem_surface_iff_norm_sub_focus.mp hp, focus_def]
  rw [P.mem_surface_iff_norm_sub_focus.mp hp] at hr
  match_scalars
  · field_simp
    ring
  · field_simp

/-- Light arriving parallel to the axis of a parabolic mirror is reflected from every point of
the mirror through its focus. -/
lemma add_norm_smul_reflectDirection {p : Space d} (hp : p ∈ P.surface) :
    p + ‖P.focus - p‖ • ((P.tangentMirror p).reflectDirection P.incidentDirection).unit =
      P.focus := by
  rw [P.reflectDirection_tangentMirror_unit hp,
    smul_inv_smul₀ (P.norm_focus_sub_pos hp).ne', add_sub_cancel]

/-- A plane wave arriving parallel to the axis of a parabolic mirror, with the boundary condition
met on the tangent plane, is reflected towards the focus. -/
lemma unit_eq_of_satisfiesBoundaryCondition {p : Space d} (hp : p ∈ P.surface)
    {E₀ E₁ : ℝ → EuclideanSpace ℝ (Fin d)} {c : ℝ} {s' : Direction d}
    (h : (P.tangentMirror p).SatisfiesBoundaryCondition
      fun t x => (planeWave E₀ c P.incidentDirection + planeWave E₁ c s') t (p + x))
    (hc : c ≠ 0) {v : Space d} (hv : v ∈ (P.tangentMirror p).plane) {u₁ u₂ : ℝ}
    (hE : ⟪E₀ u₁, basis.repr v⟫_ℝ ≠ ⟪E₀ u₂, basis.repr v⟫_ℝ)
    (hs : s' ≠ P.incidentDirection) : s'.unit = ‖P.focus - p‖⁻¹ • (P.focus - p) := by
  rw [h.eq_reflectDirection_of_add hc hv hE hs, P.reflectDirection_tangentMirror_unit hp]

/-!

## D. Path length and phase

We measure the incoming wavefront as the plane at height `h` above the vertex. A ray travels a
distance `h` minus the height of `p` from the wavefront to the point `p`, and then from `p` to
the focus.

-/

/-- All rays parallel to the axis of a parabolic mirror have the same path length from an incoming
wavefront to its focus. -/
lemma sub_add_norm_focus_sub {p : Space d} (hp : p ∈ P.surface) (h : ℝ) :
    (h - ⟪p, P.axis.unit⟫_ℝ) + ‖P.focus - p‖ = h + P.focalLength := by
  rw [norm_sub_rev, P.mem_surface_iff_norm_sub_focus.mp hp]
  ring

/-- Light parallel to the axis of a parabolic mirror reaches the focus with the same phase of the
incident wave from every point of the mirror. -/
lemma planeWave_incidentDirection_sub_norm_focus_sub_div {p : Space d} (hp : p ∈ P.surface)
    (E₀ : ℝ → EuclideanSpace ℝ (Fin d)) {c : ℝ} (hc : c ≠ 0) (t : Time) :
    planeWave E₀ c P.incidentDirection ⟨t.val - ‖P.focus - p‖ / c⟩ p =
      planeWave E₀ c P.incidentDirection ⟨t.val - P.focalLength / c⟩ 0 := by
  rw [planeWave_eq, planeWave_eq, norm_sub_rev, P.mem_surface_iff_norm_sub_focus.mp hp,
    incidentDirection_unit, inner_neg_right, inner_zero_left]
  congr 1
  field_simp
  ring

end ParabolicMirror

end Electromagnetism
