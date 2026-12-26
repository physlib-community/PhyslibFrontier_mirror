/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Reflection
public import Physlib.Relativity.LorentzGroup.Orthochronous.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.MinkowskiProduct
/-!

# Reflections in the Lorentz group

## i. Overview

A mirror reverses the direction perpendicular to it and leaves the directions along it unchanged.
In this module we define the corresponding Lorentz transformation. The reflection along a vector `w`
reverses `w` and fixes every vector orthogonal to `w` with respect to the Minkowski product. It
exists for every vector `w` which is not lightlike.

If `w` is spacelike, the reflection keeps the direction of time. It is a mirror at rest, or a mirror
moving with constant velocity. If `w` is timelike, the reflection reverses the direction of time.
For the reflection of electromagnetic waves in a plane mirror at rest, see
`PhyslibFrontier.Electromagnetism.Vacuum.PlaneMirror.LorentzReflection`.

Reflections are a simple way to find a Lorentz transformation between two given vectors. If two
vectors have the same Minkowski product with themselves, then the reflection along their difference
maps the first vector to the second.

## ii. Key results

- `LorentzGroup.reflection` : the reflection along a vector which is not lightlike.
- `LorentzGroup.isOrthochronous_reflection_iff` : a reflection keeps the direction of time if and
  only if it is along a spacelike vector.
- `LorentzGroup.reflection_sub_smul` : the reflection along the difference of two vectors with the
  same Minkowski square maps the first vector to the second.

## iii. Table of contents

- A. The reflection along a vector
- B. Reflections and the direction of time

## iv. References

* Wikipedia, Cartan–Dieudonné theorem. For a non-degenerate symmetric bilinear form, such as the
  Minkowski product, reflections generate all the linear maps which preserve the form.
  <https://en.wikipedia.org/wiki/Cartan%E2%80%93Dieudonn%C3%A9_theorem>.
  [ref: wikipedia_cartan_dieudonne_theorem]

-/

@[expose] public section

open Lorentz Lorentz.Vector
open ContinuousLinearMap (map_sub₂ map_smul₂)

namespace LorentzGroup

variable {d : ℕ} {u v w : Lorentz.Vector d}

/-!

## A. The reflection along a vector

-/

/-- The reflection along a vector `w` which is not lightlike. This Lorentz transformation reverses
`w` and fixes every vector orthogonal to `w`. -/
noncomputable def reflection (w : Lorentz.Vector d) (hw : ⟪w, w⟫ₘ ≠ 0) : LorentzGroup d :=
  ⟨LinearMap.toMatrix Lorentz.Vector.basis Lorentz.Vector.basis
    (Module.preReflection w ((2 / ⟪w, w⟫ₘ) • (minkowskiProduct w).toLinearMap)), by
    rw [← isLorentz_iff_toMatrix_mem_lorentzGroup, isLorentz_iff]
    intro p q
    simp only [Module.preReflection_apply, LinearMap.smul_apply, ContinuousLinearMap.coe_coe,
      smul_eq_mul]
    rw [map_sub₂, map_smul₂, map_sub, map_sub, map_smul, map_smul, minkowskiProduct_symm p w]
    simp only [smul_eq_mul]
    field_simp
    ring⟩

/-- The action of a reflection on a vector. It reverses the part of the vector along the direction
of the reflection. -/
lemma reflection_smul (hw : ⟪w, w⟫ₘ ≠ 0) (p : Lorentz.Vector d) :
    reflection w hw • p = p - (2 * ⟪w, p⟫ₘ / ⟪w, w⟫ₘ) • w := by
  rw [reflection, smul_eq_mulVec, ← map_apply_eq_basis_mulVec, Module.preReflection_apply,
    LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul, div_mul_eq_mul_div]

/-- A reflection reverses the vector it is along. -/
lemma reflection_smul_self (hw : ⟪w, w⟫ₘ ≠ 0) : reflection w hw • w = -w := by
  rw [reflection_smul, mul_div_cancel_right₀ _ hw]
  module

/-- A reflection fixes every vector orthogonal to the vector it is along. -/
lemma reflection_smul_of_minkowskiProduct_eq_zero (hw : ⟪w, w⟫ₘ ≠ 0) (hu : ⟪w, u⟫ₘ = 0) :
    reflection w hw • u = u := by
  rw [reflection_smul, hu, mul_zero, zero_div, _root_.zero_smul, sub_zero]

/-- If two vectors have the same Minkowski square, then the reflection along their difference maps
the first vector to the second. -/
lemma reflection_sub_smul (huv : ⟪u, u⟫ₘ = ⟪v, v⟫ₘ) (hw : ⟪u - v, u - v⟫ₘ ≠ 0) :
    reflection (u - v) hw • u = v := by
  have h : 2 * ⟪u - v, u⟫ₘ = ⟪u - v, u - v⟫ₘ := by
    rw [minkowskiProduct_sub_sub_self, map_sub₂, minkowskiProduct_symm v u, ← huv]
    ring
  rw [reflection_smul, h, div_self hw, one_smul, sub_sub_cancel]

/-!

## B. Reflections and the direction of time

-/

/-- A reflection keeps the direction of time if and only if it is along a spacelike vector. -/
lemma isOrthochronous_reflection_iff (hw : ⟪w, w⟫ₘ ≠ 0) :
    IsOrthochronous (reflection w hw) ↔ ⟪w, w⟫ₘ < 0 := by
  rw [← isOrthochronous_inv_iff, isOrthochronous_iff_toVector_timeComponet_nonneg,
    ← minkowskiProduct_basis_inl_left, minkowskiProduct_symm,
    ← smul_timeComponent_eq_toVector_minkowskiProduct, reflection_smul,
    timeComponent_sub, timeComponent_smul, timeComponent_basis_sum_inl, minkowskiProduct_symm,
    minkowskiProduct_basis_inl_left, div_mul_eq_mul_div, sub_nonneg]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra hpos
    rw [div_le_one ((not_lt.mp hpos).lt_of_ne' hw)] at h
    nlinarith [minkowskiProduct_self_le_timeComponent_sq w, (not_lt.mp hpos).lt_of_ne' hw]
  · exact (div_nonpos_of_nonneg_of_nonpos (by nlinarith [sq_nonneg w.timeComponent]) h.le).trans
      zero_le_one

end LorentzGroup
