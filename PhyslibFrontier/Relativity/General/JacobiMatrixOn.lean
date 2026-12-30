/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.General.OpticalRiccatiOn
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
/-!

# Null focusing from the screen Jacobi equation

## i. Overview

In a parallel orthonormal screen frame along a null geodesic, the columns of a Jacobi
matrix describe transverse separations of neighbouring rays. We take their equation
of geodesic deviation as input. We do not require independence of the columns or
exclude solutions with both separation and relative velocity zero.

The conserved Wronskian lets us impose the twist-free condition just at the source.
Where the separation matrix is invertible, relative velocity times its inverse gives
the optical matrix. Its evolution controls the time to loss of rank. For rays normal
to a surface the natural initial separation matrix is the identity, with initial
relative velocity determined by the shape operator.

## ii. Key results

- `JacobiMatrixOn.wronskian_eq` : conservation even across singular matrices.
- `JacobiMatrixOn.opticalRiccatiOn` : twist-free evolution on the regular set.
- `JacobiMatrixOn.exists_det_eq_zero` : focusing bound from initial optical data.

## iii. Table of contents

- A. Screen Jacobi equation
- B. Conservation of the Wronskian
- C. Optical evolution
- D. Focusing

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, [Section 3.2, equations (3.5)–(3.7)](https://arxiv.org/pdf/2206.05939#page=12).
  [ref: steinbauer2022singularity]

-/

@[expose] public section

open Set Matrix
open scoped Matrix.Norms.Operator

namespace GeneralRelativity

/-!

## A. Screen Jacobi equation

-/

/-- Geodesic deviation for transverse separation `A` and relative velocity `V` under
symmetric tidal curvature `R` over the affine parameter range `s`. -/
structure JacobiMatrixOn {d : ℕ} (A V R : ℝ → Matrix (Fin d) (Fin d) ℝ) (s : Set ℝ) : Prop where
  /-- The screen has positive dimension. -/
  dimension_pos : 0 < d
  /-- The tidal operator is self-adjoint in the screen metric. -/
  symmetric : ∀ t ∈ s, (R t).IsSymm
  /-- Relative velocity is the rate of separation. -/
  velocity : ∀ t ∈ s, HasDerivWithinAt A (V t) s t
  /-- Tidal curvature determines the relative acceleration. -/
  acceleration : ∀ t ∈ s, HasDerivWithinAt V (-(R t * A t)) s t

namespace JacobiMatrixOn

variable {d : ℕ} {A V R : ℝ → Matrix (Fin d) (Fin d) ℝ} {s u : Set ℝ} {a b t : ℝ}

lemma mono (h : JacobiMatrixOn A V R s) (hu : u ⊆ s) : JacobiMatrixOn A V R u :=
  ⟨h.dimension_pos, fun t ht => h.symmetric t (hu ht),
    fun t ht => (h.velocity t (hu ht)).mono hu,
    fun t ht => (h.acceleration t (hu ht)).mono hu⟩

/-!

## B. Conservation of the Wronskian

-/

/-- The screen Wronskian of the separation matrix `A` and relative velocity `V`.
Its vanishing characterizes twist-free motion wherever the separation is invertible. -/
noncomputable def wronskian (A V : ℝ → Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    Matrix (Fin d) (Fin d) ℝ := (V t)ᵀ * A t - (A t)ᵀ * V t

lemma wronskian_apply : wronskian A V t = (V t)ᵀ * A t - (A t)ᵀ * V t := rfl

/-- The Wronskian of a screen Jacobi matrix has zero rate of change. -/
lemma hasDerivWithinAt_wronskian (h : JacobiMatrixOn A V R s) (ht : t ∈ s) :
    HasDerivWithinAt (wronskian A V) 0 s t := by
  let L : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    ⟨(transposeLinearEquiv _ _ ℝ ℝ).toLinearMap, continuous_id.matrix_transpose⟩
  have hV := h.acceleration t ht
  have hA := h.velocity t ht
  have hv : HasDerivWithinAt (fun x => (V x)ᵀ) (-(R t * A t))ᵀ s t :=
    (L.hasFDerivAt).comp_hasDerivWithinAt t hV
  have ha : HasDerivWithinAt (fun x => (A x)ᵀ) (V t)ᵀ s t :=
    (L.hasFDerivAt).comp_hasDerivWithinAt t hA
  simpa only [Pi.mul_def, Pi.sub_def, transpose_neg, transpose_mul, (h.symmetric t ht).eq,
    neg_mul, mul_neg, Matrix.mul_assoc, add_comm, sub_self] using! (hv.mul hA).sub (ha.mul hV)

/-- The screen Wronskian stays at its initial value even when the beam loses rank. -/
lemma wronskian_eq (h : JacobiMatrixOn A V R (Icc a b)) (ht : t ∈ Icc a b) :
    wronskian A V t = wronskian A V a := by
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (C := 0)
    (fun _ hx => h.hasDerivWithinAt_wronskian hx) (fun _ _ => by simp) t ht
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using he

/-!

## C. Optical evolution

-/

/-- An initially vanishing Wronskian makes the optical matrix symmetric wherever defined. -/
lemma isSymm_mul_inv (h : JacobiMatrixOn A V R (Icc a b))
    (hw : (V a)ᵀ * A a = (A a)ᵀ * V a) (ht : t ∈ Icc a b) (hd : (A t).det ≠ 0) :
    (V t * (A t)⁻¹).IsSymm := by
  have he := h.wronskian_eq ht
  rw [wronskian_apply, wronskian_apply, hw, sub_self, sub_eq_zero] at he
  have hi := Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr hd)
  have ht' : (A t)⁻¹ᵀ * (A t)ᵀ = 1 := by rw [← transpose_mul, hi, transpose_one]
  exact show (V t * (A t)⁻¹)ᵀ = V t * (A t)⁻¹ from by
    rw [transpose_mul, ← mul_one ((A t)⁻¹ᵀ * (V t)ᵀ), ← hi, ← Matrix.mul_assoc,
      Matrix.mul_assoc _ (V t)ᵀ, he, ← Matrix.mul_assoc _ (A t)ᵀ, ht', one_mul]

/-- The optical matrix of a regular beam obeys the matrix Riccati equation even
in the presence of twist. -/
lemma hasDerivWithinAt_mul_inv (h : JacobiMatrixOn A V R s) (ht : t ∈ s)
    (hd : (A t).det ≠ 0) :
    HasDerivWithinAt (fun x => V x * (A x)⁻¹)
      (-(V t * (A t)⁻¹ * (V t * (A t)⁻¹)) - R t) s t := by
  have hi := Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr hd)
  have hinv : HasDerivWithinAt (fun x => (A x)⁻¹) (-((A t)⁻¹ * V t * (A t)⁻¹)) s t := by
    have hu := (A t).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr hd)
    simp only [nonsing_inv_eq_ringInverse, Ring.inverse_of_isUnit hu]
    exact (hasFDerivAt_ringInverse (𝕜 := ℝ) hu.unit).comp_hasDerivWithinAt t (h.velocity t ht)
  simpa only [Pi.mul_def, neg_mul, mul_neg, Matrix.mul_assoc, hi, mul_one, sub_eq_add_neg,
    add_comm] using! (h.acceleration t ht).mul hinv

/-- An initially twist-free beam satisfies twist-free optical evolution on the entire
regular part of the parameter interval. -/
lemma opticalRiccatiOn (h : JacobiMatrixOn A V R (Icc a b))
    (hw : (V a)ᵀ * A a = (A a)ᵀ * V a) :
    OpticalRiccatiOn (fun x => V x * (A x)⁻¹) R {x ∈ Icc a b | (A x).det ≠ 0} where
  dimension_pos := h.dimension_pos
  symmetric := fun _ ht => h.isSymm_mul_inv hw ht.1 ht.2
  continuousOn := by
    intro i j x hx
    exact ((entryContinuousLinearMap ℝ ℝ i j).hasFDerivAt.comp_hasDerivWithinAt x
      (h.hasDerivWithinAt_mul_inv hx.1 hx.2)).continuousWithinAt.mono (sep_subset _ _)
  equation := by
    intro x hx i j
    have hm := interior_subset hx
    have he := (h.hasDerivWithinAt_mul_inv hm.1 hm.2).hasDerivAt
      (Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp hx) (sep_subset _ _))
    exact (entryContinuousLinearMap ℝ ℝ i j).hasFDerivAt.comp_hasDerivAt x he

/-!

## D. Focusing

-/

/-- Under null convergence an initially converging twist-free beam loses rank no later
than a shear-free vacuum beam with the same initial expansion and screen dimension. -/
lemma exists_det_eq_zero (h : JacobiMatrixOn A V R (Icc a b))
    (hw : (V a)ᵀ * A a = (A a)ᵀ * V a) (hR : ∀ x ∈ Ioo a b, 0 ≤ (R x).trace)
    (hA : (A a).det ≠ 0) (ha : (V a * (A a)⁻¹).trace < 0)
    (hb : a - d / (V a * (A a)⁻¹).trace ≤ b) :
    ∃ t ∈ Ioc a (a - d / (V a * (A a)⁻¹).trace), (A t).det = 0 :=
  (h.opticalRiccatiOn hw).exists_det_eq_zero hR hA ha hb

/-- For an initially orthonormal beam with symmetric initial velocity and negative
initial expansion, null convergence forces a nonzero initial separation to vanish
by the shear-free vacuum focusing time. -/
lemma exists_mulVec_eq_zero_of_eq_one (h : JacobiMatrixOn A V R (Icc a b))
    (hA : A a = 1) (hV : (V a).IsSymm) (hR : ∀ x ∈ Ioo a b, 0 ≤ (R x).trace)
    (ha : (V a).trace < 0) (hb : a - d / (V a).trace ≤ b) :
    ∃ t ∈ Ioc a (a - d / (V a).trace), ∃ v ≠ 0, A t *ᵥ v = 0 := by
  have hw : (V a)ᵀ * A a = (A a)ᵀ * V a := by simp [hA, hV.eq]
  have he := h.exists_det_eq_zero hw hR (by simp [hA]) (by simpa [hA] using ha)
    (by simpa [hA] using hb)
  simpa only [hA, inv_one, mul_one, Matrix.exists_mulVec_eq_zero_iff] using he

/-- For rays from a point, the optical matrix is symmetric at every regular parameter. -/
lemma isSymm_mul_inv_of_eq_zero (h : JacobiMatrixOn A V R (Icc a b)) (hA : A a = 0)
    (ht : t ∈ Icc a b) (hd : (A t).det ≠ 0) : (V t * (A t)⁻¹).IsSymm :=
  h.isSymm_mul_inv (by simp [hA]) ht hd

/-- Under null convergence a beam from a point that starts converging at a regular
slice loses rank again within the focusing bound measured from that slice. -/
lemma exists_det_eq_zero_of_eq_zero (h : JacobiMatrixOn A V R (Icc a b))
    (hA : A a = 0) (hR : ∀ x ∈ Ioo a b, 0 ≤ (R x).trace)
    (ht : t ∈ Icc a b) (hd : (A t).det ≠ 0) (he : (V t * (A t)⁻¹).trace < 0)
    (hb : t - d / (V t * (A t)⁻¹).trace ≤ b) :
    ∃ x ∈ Ioc t (t - d / (V t * (A t)⁻¹).trace), (A x).det = 0 := by
  have hw := h.wronskian_eq ht
  simp only [wronskian_apply, hA, transpose_zero, mul_zero, zero_mul, sub_self, sub_eq_zero] at hw
  exact (h.mono (Icc_subset_Icc ht.1 le_rfl)).exists_det_eq_zero hw
    (fun x hx => hR x ⟨ht.1.trans_lt hx.1, hx.2⟩) hd he hb

end JacobiMatrixOn

end GeneralRelativity
