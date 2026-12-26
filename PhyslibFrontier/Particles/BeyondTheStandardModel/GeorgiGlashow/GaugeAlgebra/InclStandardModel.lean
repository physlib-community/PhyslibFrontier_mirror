/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import PhyslibFrontier.Particles.BeyondTheStandardModel.GeorgiGlashow.GaugeAlgebra.Basic
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.AddOfCommute
public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.DirectSum
public import PhyslibFrontier.QFT.FermionRepresentation.OfCharges
/-!

# The Standard Model gauge algebra inside the Georgi–Glashow gauge algebra

## i. Overview

The Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` sits inside the Georgi–Glashow gauge
algebra `su(5)` as block-diagonal matrices. The color `su(3)` acts on the first three of the five
indices, and the weak `su(2)` on the last two. The hypercharge generator is
`diag(-1/3, -1/3, -1/3, 1/2, 1/2)`. So the defining `5` of `su(5)` is
`(3, 1)_{-1/3} ⊕ (1, 2)_{1/2}`, written `(color, weak)_hypercharge`.

## ii. Key results

- `GeorgiGlashow.GaugeAlgebra.inclStandardModel` : the embedding of the Standard Model gauge
  algebra in `su(5)`.
- `GeorgiGlashow.GaugeAlgebra.injective_inclStandardModel` : the embedding is injective.

## iii. Table of contents

- A. The embedding of the Standard Model gauge algebra

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the strong, weak and electromagnetic forces from the single gauge
  group `SU(5)`), https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.1 (the Standard Model
  gauge group as block-diagonal matrices in `SU(5)`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS1. [ref: baez_guts_notes]

-/

@[expose] public section

namespace GeorgiGlashow

open FermionRepresentation

/-!

## A. The embedding of the Standard Model gauge algebra

-/

/-- The embedding of the Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` in the Georgi–Glashow
  gauge algebra `su(5)`. The color `su(3)` acts on the first three indices of the `5`, the weak
  `su(2)` on the last two, and the hypercharge generator is `diag(-1/3, -1/3, -1/3, 1/2, 1/2)`. -/
noncomputable def GaugeAlgebra.inclStandardModel :
    StandardModel.GaugeAlgebra →ₗ⁅ℝ⁆ GaugeAlgebra :=
  ((((defining 3).comp (LieHom.fst ℝ (SULieAlgebra 3 ℂ)
      (SULieAlgebra 2 ℂ × U1LieAlgebra))).directSum
    ((defining 2).comp ((LieHom.fst ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
      (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra))))).addOfCommute
    ((ofCharges (Fin.append (fun _ : Fin 3 => -1 / 3) (fun _ : Fin 2 => 1 / 2))
      (by rw [Fin.sum_univ_add]; norm_num)).comp
        ((LieHom.snd ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
          (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra))))
    (fun a b => by
      rw [representationMatrix_comp, representationMatrix_ofCharges]
      exact (commute_diagonal_append_representationMatrix_directSum _ _
        (Matrix.scalar_commute _ (Commute.all _) _)
        (Matrix.scalar_commute _ (Commute.all _) _)).symm.smul_right _)).toLieHom

/-- Between two color indices, the image in `su(5)` of a Standard Model generator is its color
  matrix minus a third of its hypercharge component. -/
lemma GaugeAlgebra.val_inclStandardModel_castAdd_castAdd (a : StandardModel.GaugeAlgebra)
    (c d : Fin 3) : (GaugeAlgebra.inclStandardModel a).1 (Fin.castAdd 2 c) (Fin.castAdd 2 d) =
      a.1.1 c d - U1LieAlgebra.toReal a.2.2 / 3 * (1 : Matrix (Fin 3) (Fin 3) ℂ) c d := by
  obtain rfl | h := eq_or_ne c d
  · simp [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_ofCharges]
    ring
  · have h' := (Fin.castAdd_injective 3 2).ne h
    simp [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_ofCharges, h, h']

/-- Between two weak indices, the image in `su(5)` of a Standard Model generator is its weak
  matrix plus half of its hypercharge component. -/
lemma GaugeAlgebra.val_inclStandardModel_natAdd_natAdd (a : StandardModel.GaugeAlgebra)
    (k l : Fin 2) : (GaugeAlgebra.inclStandardModel a).1 (Fin.natAdd 3 k) (Fin.natAdd 3 l) =
      a.2.1.1 k l + U1LieAlgebra.toReal a.2.2 / 2 * (1 : Matrix (Fin 2) (Fin 2) ℂ) k l := by
  obtain rfl | h := eq_or_ne k l
  · simp [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_ofCharges]
    ring
  · have h' := (Fin.natAdd_injective 2 3).ne h
    simp [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_ofCharges, h, h']

/-- No Standard Model generator takes a weak index of the `5` to a color index. -/
lemma GaugeAlgebra.val_inclStandardModel_castAdd_natAdd (a : StandardModel.GaugeAlgebra)
    (c : Fin 3) (k : Fin 2) :
    (GaugeAlgebra.inclStandardModel a).1 (Fin.castAdd 2 c) (Fin.natAdd 3 k) = 0 := by
  have h : Fin.castAdd 2 c ≠ Fin.natAdd 3 k := finSumFinEquiv.injective.ne Sum.inl_ne_inr
  simp [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_ofCharges, h]

/-- No Standard Model generator takes a color index of the `5` to a weak index. -/
lemma GaugeAlgebra.val_inclStandardModel_natAdd_castAdd (a : StandardModel.GaugeAlgebra)
    (k : Fin 2) (c : Fin 3) :
    (GaugeAlgebra.inclStandardModel a).1 (Fin.natAdd 3 k) (Fin.castAdd 2 c) = 0 := by
  have h : Fin.natAdd 3 k ≠ Fin.castAdd 2 c := finSumFinEquiv.injective.ne Sum.inr_ne_inl
  simp [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_ofCharges, h]

/-- The hypercharge generator is diagonal in `su(5)`, with charge `-1/3` on the color indices and
  `1/2` on the weak indices. -/
lemma GaugeAlgebra.val_inclStandardModel_hypercharge (y : U1LieAlgebra) :
    (GaugeAlgebra.inclStandardModel (0, 0, y)).1 = U1LieAlgebra.toReal y • Matrix.diagonal fun i =>
      ((Fin.append (fun _ : Fin 3 => -1 / 3) (fun _ : Fin 2 => 1 / 2) i : ℝ) : ℂ) := by
  rw [GaugeAlgebra.inclStandardModel, val_toLieHom, representationMatrix_addOfCommute,
    representationMatrix_directSum]
  simp [representationMatrix_ofCharges]

/-- Different Standard Model generators have different images in `su(5)`, so the Standard Model
  gauge algebra is a subalgebra of it. -/
lemma GaugeAlgebra.injective_inclStandardModel :
    Function.Injective GaugeAlgebra.inclStandardModel := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X, W, y⟩ ha
  have hWk (k l : Fin 2) := GaugeAlgebra.val_inclStandardModel_natAdd_natAdd (X, W, y) k l
  have hXc (c d : Fin 3) := GaugeAlgebra.val_inclStandardModel_castAdd_castAdd (X, W, y) c d
  simp only [ha, ZeroMemClass.coe_zero, Matrix.zero_apply] at hWk hXc
  have hy : y = 0 := by
    have hW := W.val_zero_zero_add_val_one_one_eq_zero
    have h : ((U1LieAlgebra.toReal y : ℝ) : ℂ) = 0 := by
      have h0 := hWk 0 0
      have h1 := hWk 1 1
      rw [Matrix.one_apply_eq] at h0 h1
      linear_combination -h0 - h1 - hW
    exact U1LieAlgebra.toReal.map_eq_zero_iff.mp (Complex.ofReal_eq_zero.mp h)
  subst hy
  have hX : X = 0 := Subtype.ext <| Matrix.ext fun c d => by simpa using (hXc c d).symm
  have hW : W = 0 := Subtype.ext <| Matrix.ext fun k l => by simpa using (hWk k l).symm
  rw [hX, hW]
  rfl

end GeorgiGlashow
