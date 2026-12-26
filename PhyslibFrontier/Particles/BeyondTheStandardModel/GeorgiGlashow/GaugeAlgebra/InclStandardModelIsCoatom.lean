/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Bilinear
public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.XYBosonGenerator
/-!

# The Standard Model gauge algebra is a maximal subalgebra of `su(5)`

## i. Overview

No gauge algebra lies strictly between the Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` and
the Georgi–Glashow gauge algebra `su(5)`. That is, the first is a maximal subalgebra of the second.

The reason is that the X and Y bosons form a single multiplet of the Standard Model, the
`(3, 2)_{-5/6}` with its antiparticles. A larger subalgebra has a generator outside the Standard
Model, so it contains an X and Y boson generator. Gluons, weak bosons and the hypercharge boson
turn this one into all the others, so the subalgebra is all of `su(5)`.

## ii. Key results

- `GeorgiGlashow.GaugeAlgebra.xyBosonBlocks` : the blocks of the X and Y boson generators in a
  subalgebra that contains the Standard Model gauge algebra.
- `GeorgiGlashow.GaugeAlgebra.xyBosonGenerator_mem_of_range_inclStandardModel_le` : with the
  Standard Model, one X and Y boson generator gives them all.
- `GeorgiGlashow.GaugeAlgebra.isCoatom_range_inclStandardModel` : the Standard Model gauge algebra
  is a maximal subalgebra of `su(5)`.

## iii. Table of contents

- A. One X and Y boson generator gives them all
- B. The Standard Model gauge algebra is a maximal subalgebra

## iv. References

* Wikipedia contributors, X and Y bosons, section Origin (the adjoint `24` of `SU(5)` is that of
  the Standard Model with the X and Y bosons in the `(3, 2)_{-5/6} ⊕ (3̄, 2)_{5/6}`).
  <https://en.wikipedia.org/wiki/X_and_Y_bosons#Origin>. [ref: wikipedia_x_and_y_bosons]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4, Table I,
  row 25, where `su(5)` is a minimal extension of the Standard Model gauge algebra,
  https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]

-/

@[expose] public section

open Matrix

namespace GeorgiGlashow

namespace GaugeAlgebra

/-!

## A. One X and Y boson generator gives them all

-/

variable {H : LieSubalgebra ℝ GaugeAlgebra}

/-- The hypercharge boson turns an X and Y boson generator into any complex multiple of it. So in a
  subalgebra of `su(5)` that contains the Standard Model gauge algebra, the blocks of the X and Y
  boson generators form a complex vector space. -/
noncomputable def xyBosonBlocks (hH : inclStandardModel.range ≤ H) :
    Submodule ℂ (Matrix (Fin 3) (Fin 2) ℂ) where
  carrier := {B | xyBosonGenerator B ∈ H}
  zero_mem' := by simp
  add_mem' hB hC := by simpa using H.add_mem hB hC
  smul_mem' z B hB := by
    have hI : xyBosonGenerator (Complex.I • B) ∈ H := by
      have h := H.smul_mem (-6 / 5)
        (H.lie_mem (hH (inclStandardModel.mem_range_self (0, 0, U1LieAlgebra.toReal.symm 1))) hB)
      rw [inclStandardModel_lie_xyBosonGenerator, ← map_smul] at h
      convert h using 2
      ext c k
      simp only [Matrix.smul_apply, smul_eq_mul, ZeroMemClass.coe_zero, Matrix.zero_mul,
        Matrix.mul_zero, sub_self, LinearEquiv.apply_symm_apply, Complex.ofReal_one, one_mul,
        zero_add, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat]
      ring
    have hz : z • B = z.re • B + z.im • Complex.I • B := by
      ext c k
      simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      linear_combination -(B c k) * Complex.re_add_im z
    rw [Set.mem_ofPred_eq, hz, map_add, map_smul, map_smul]
    exact H.add_mem (H.smul_mem _ hB) (H.smul_mem _ hI)

/-- A block belongs to `xyBosonBlocks` exactly when the subalgebra contains its X and Y boson
  generator. -/
lemma mem_xyBosonBlocks (hH : inclStandardModel.range ≤ H) (B : Matrix (Fin 3) (Fin 2) ℂ) :
    B ∈ xyBosonBlocks hH ↔ xyBosonGenerator B ∈ H := Iff.rfl

/-- The gluons turn the block of an X and Y boson generator into its product with any color
  matrix. -/
lemma mul_mem_xyBosonBlocks (hH : inclStandardModel.range ≤ H) {B : Matrix (Fin 3) (Fin 2) ℂ}
    (hB : B ∈ xyBosonBlocks hH) (M : Matrix (Fin 3) (Fin 3) ℂ) : M * B ∈ xyBosonBlocks hH := by
  have h : (xyBosonBlocks hH).comap (mulRightLinearMap (Fin 3) ℂ B) = ⊤ := by
    refine SULieAlgebra.submodule_eq_top_of_one_mem_of_val_mem (by simpa using hB) fun x => ?_
    refine ((xyBosonBlocks hH).smul_mem_iff Complex.I_ne_zero).mp ((mem_xyBosonBlocks hH _).mpr ?_)
    simpa [inclStandardModel_lie_xyBosonGenerator] using
      H.lie_mem (hH (inclStandardModel.mem_range_self (x, 0, 0))) hB
  exact Submodule.eq_top_iff'.mp h M

/-- The weak bosons turn the block of an X and Y boson generator into its product with any weak
  matrix. -/
lemma mul_mem_xyBosonBlocks_right (hH : inclStandardModel.range ≤ H)
    {B : Matrix (Fin 3) (Fin 2) ℂ} (hB : B ∈ xyBosonBlocks hH) (N : Matrix (Fin 2) (Fin 2) ℂ) :
    B * N ∈ xyBosonBlocks hH := by
  have h : (xyBosonBlocks hH).comap (mulLeftLinearMap (Fin 2) ℂ B) = ⊤ := by
    refine SULieAlgebra.submodule_eq_top_of_one_mem_of_val_mem (by simpa using hB) fun x => ?_
    refine ((xyBosonBlocks hH).smul_mem_iff Complex.I_ne_zero).mp ((mem_xyBosonBlocks hH _).mpr ?_)
    simpa [inclStandardModel_lie_xyBosonGenerator] using
      H.lie_mem (hH (inclStandardModel.mem_range_self (0, x, 0))) hB
  exact Submodule.eq_top_iff'.mp h N

/-- A subalgebra of `su(5)` that contains the Standard Model gauge algebra and one nonzero X and Y
  boson generator contains all the X and Y boson generators. -/
lemma xyBosonGenerator_mem_of_range_inclStandardModel_le (hH : inclStandardModel.range ≤ H)
    {B : Matrix (Fin 3) (Fin 2) ℂ} (hB : B ≠ 0) (hBH : xyBosonGenerator B ∈ H)
    (C : Matrix (Fin 3) (Fin 2) ℂ) : xyBosonGenerator C ∈ H := by
  obtain ⟨c, k, hck⟩ : ∃ c k, B c k ≠ 0 := by
    by_contra! h
    exact hB (Matrix.ext h)
  rw [← mem_xyBosonBlocks hH, matrix_eq_sum_single C]
  refine Submodule.sum_mem _ fun d _ => Submodule.sum_mem _ fun l _ => ?_
  have h := mul_mem_xyBosonBlocks_right hH
    (mul_mem_xyBosonBlocks hH ((mem_xyBosonBlocks hH B).mpr hBH) (single d c (C d l)))
    (single k l (B c k)⁻¹)
  rwa [single_mul_mul_single, mul_inv_cancel_right₀ hck] at h

/-!

## B. The Standard Model gauge algebra is a maximal subalgebra

-/

/-- The Standard Model gauge algebra is a maximal subalgebra of the Georgi–Glashow gauge algebra
  `su(5)`. It is not all of `su(5)`, and the only larger subalgebra is `su(5)` itself. -/
lemma isCoatom_range_inclStandardModel : IsCoatom inclStandardModel.range := by
  refine ⟨fun h => ?_, fun H hH => ?_⟩
  · obtain ⟨a, ha⟩ : xyBosonGenerator (single 0 0 1) ∈ inclStandardModel.range :=
      h ▸ LieSubalgebra.mem_top _
    have h0 := val_inclStandardModel_castAdd_natAdd a 0 0
    rw [show inclStandardModel a = _ from ha, val_xyBosonGenerator_castAdd_natAdd,
      single_apply_same] at h0
    exact one_ne_zero h0
  · obtain ⟨X, hXH, hX⟩ := exists_mem_notMem_of_lt hH
    obtain ⟨a, B, rfl⟩ := exists_eq_inclStandardModel_add_xyBosonGenerator X
    have ha (a : StandardModel.GaugeAlgebra) : inclStandardModel a ∈ H :=
      hH.le (inclStandardModel.mem_range_self a)
    have hB : B ≠ 0 := by
      rintro rfl
      exact hX (by simp)
    have hBH : xyBosonGenerator B ∈ H := by simpa using H.sub_mem hXH (ha a)
    refine eq_top_iff.mpr fun Y _ => ?_
    obtain ⟨b, C, rfl⟩ := exists_eq_inclStandardModel_add_xyBosonGenerator Y
    exact H.add_mem (ha b) (xyBosonGenerator_mem_of_range_inclStandardModel_le hH.le hB hBH C)

end GaugeAlgebra

end GeorgiGlashow
