/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.FourColorRepresentation
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.OneGeneration
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.Hypercharge
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
/-!

# The Standard Model gauge algebra inside the Pati–Salam gauge algebra

## i. Overview

The Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` contains the Standard Model gauge algebra
`su(3) ⊕ su(2) ⊕ u(1)`. This file gives the embedding.

- The color `su(3)` acts on the three quark colors, the first three of the four Pati–Salam
  colors, through `PatiSalam.fourColorRepresentation`.
- The weak `su(2)` is the left-handed `su(2)` of the Pati–Salam model.
- The hypercharge generator is `Y = T_3R + (B - L) / 2`. Here `T_3R` is the third component of
  the right-handed weak isospin, and `(B - L) / 2` is half the baryon number minus the lepton
  number, a generator of `su(4)`.

Through this embedding the Standard Model generators act on the `16` fermions of
`PatiSalam.oneGeneration`. Under color and weak isospin, the `(4, 2, 1)` splits into a quark
doublet and a lepton doublet, `(3 ⊕ 1, 2)`. The `(4̄, 1, 2)` splits into two copies of `3̄ ⊕ 1`,
which are weak singlets. The hypercharge generator acts on each fermion by its hypercharge,
`PatiSalam.hypercharge`.

## ii. Key results

- `PatiSalam.GaugeAlgebra.inclStandardModel` : the embedding of the Standard Model gauge algebra.
- `PatiSalam.GaugeAlgebra.injective_inclStandardModel` : the embedding is injective.
- `PatiSalam.representationMatrix_oneGeneration_inclStandardModel_castAdd_castAdd` and
  `PatiSalam.representationMatrix_oneGeneration_inclStandardModel_natAdd_natAdd` : the color and
  weak generators acting on the `(4, 2, 1)` and on the `(4̄, 1, 2)`.
- `PatiSalam.representationMatrix_oneGeneration_inclStandardModel_eq_smul_diagonal_hypercharge` :
  the hypercharge generator acts on each fermion by its hypercharge.

## iii. Table of contents

- A. The embedding of the Standard Model gauge algebra
- B. The Standard Model generators acting on one generation

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the original paper of the model),
  https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the map `β`
  of the Standard Model group into the Pati–Salam group, and Theorem 3),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]
* Wikipedia contributors, Chirality (physics), section Chiral symmetry, subsection An application
  in particle physics (the electric charge `Q = T_3L + T_3R + (B - L) / 2`).
  <https://en.wikipedia.org/wiki/Chirality_(physics)#An_application_in_particle_physics>.
  [ref: wikipedia_chirality_physics]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section II, Eq. (1), where `α` is the embedding of the Standard Model gauge algebra in the
  extension, https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The embedding of the Standard Model gauge algebra

-/

/-- The embedding of the Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` in the Pati–Salam
  gauge algebra `su(4) ⊕ su(2) ⊕ su(2)`. The color `su(3)` acts on the three quark colors, the
  weak `su(2)` is the left-handed `su(2)`, and the hypercharge generator is sent to
  `T_3R + (B - L) / 2`. -/
noncomputable def GaugeAlgebra.inclStandardModel :
    StandardModel.GaugeAlgebra →ₗ⁅ℝ⁆ GaugeAlgebra :=
  (fourColorRepresentation.toLieHom.comp
      ((LieHom.fst ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra)).prod
        ((LieHom.snd ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
          (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra))))).prod
    (((LieHom.fst ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
        (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra))).prod
      ((ofCharges thirdRightIsospin sum_thirdRightIsospin_eq_zero).toLieHom.comp
        ((LieHom.snd ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
          (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra)))))

/-- The `su(4)` component of the image of a Standard Model generator `a` is its color matrix on
  the three quark colors, plus its hypercharge component times `(B - L) / 2`. -/
lemma GaugeAlgebra.inclStandardModel_fst (a : StandardModel.GaugeAlgebra) :
    (GaugeAlgebra.inclStandardModel a).1 = fourColorRepresentation.toLieHom (a.1, a.2.2) := rfl

/-- The left-handed `su(2)` component of the image of a Standard Model generator is its weak
  isospin component. -/
@[simp]
lemma GaugeAlgebra.inclStandardModel_snd_fst (a : StandardModel.GaugeAlgebra) :
    (GaugeAlgebra.inclStandardModel a).2.1 = a.2.1 := rfl

/-- The right-handed `su(2)` component of the image of a Standard Model generator is its
  hypercharge component times `T_3R`. -/
lemma GaugeAlgebra.inclStandardModel_snd_snd (a : StandardModel.GaugeAlgebra) :
    (GaugeAlgebra.inclStandardModel a).2.2 = U1LieAlgebra.toReal a.2.2 •
      SULieAlgebra.diagonal thirdRightIsospin sum_thirdRightIsospin_eq_zero := rfl

/-- Different Standard Model generators have different images in the Pati–Salam gauge algebra, so
  the Standard Model gauge algebra is a subalgebra of it. -/
lemma GaugeAlgebra.injective_inclStandardModel :
    Function.Injective GaugeAlgebra.inclStandardModel := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X, W, y⟩ ha
  have hW : W = 0 := congrArg (fun b : GaugeAlgebra => b.2.1) ha
  have hy : y = 0 := by
    have h := congrArg (fun b : GaugeAlgebra => b.2.2.1 1 1) ha
    simpa [GaugeAlgebra.inclStandardModel_snd_snd] using h
  have hX : X = 0 := Subtype.ext <| Matrix.ext fun i j => by
    have h := congrArg (fun b : GaugeAlgebra => b.1.1 (Fin.castAdd 1 i) (Fin.castAdd 1 j)) ha
    simpa [GaugeAlgebra.inclStandardModel_fst, val_toLieHom,
      representationMatrix_fourColorRepresentation, hy] using h
  rw [hW, hy, hX]
  rfl

/-!

## B. The Standard Model generators acting on one generation

A Standard Model generator is the sum of a color and weak generator and a hypercharge generator.
The two are treated separately.

-/

/-- Under the color and weak generators of the Standard Model, the left-handed doublets of the
  Pati–Salam model, the `(4, 2, 1)`, are a quark doublet and a lepton doublet, `(3 ⊕ 1, 2)`. -/
lemma representationMatrix_oneGeneration_inclStandardModel_castAdd_castAdd (X : SULieAlgebra 3 ℂ)
    (W : SULieAlgebra 2 ℂ) (i j : Fin (4 * 2)) :
    oneGeneration.representationMatrix (GaugeAlgebra.inclStandardModel (X, W, 0))
        (Fin.castAdd (4 * 2) i) (Fin.castAdd (4 * 2) j) =
      (((defining 3).directSum (trivial _ 1)).tensorProduct (defining 2)).representationMatrix
        (X, W) i j := by
  rw [representationMatrix_oneGeneration_castAdd_castAdd, representationMatrix_tensorProduct,
    representationMatrix_tensorProduct, defining_representationMatrix,
    GaugeAlgebra.inclStandardModel_fst, val_toLieHom, representationMatrix_fourColorRepresentation,
    map_zero, zero_smul, add_zero]
  rfl

/-- Under the color and weak generators of the Standard Model, the conjugates of the right-handed
  fermions of the Pati–Salam model, the `(4̄, 1, 2)`, are two copies of `3̄ ⊕ 1`, all weak
  singlets. -/
lemma representationMatrix_oneGeneration_inclStandardModel_natAdd_natAdd (X : SULieAlgebra 3 ℂ)
    (W : SULieAlgebra 2 ℂ) (i j : Fin (4 * 2)) :
    oneGeneration.representationMatrix (GaugeAlgebra.inclStandardModel (X, W, 0))
        (Fin.natAdd (4 * 2) i) (Fin.natAdd (4 * 2) j) =
      (((defining 3).directSum (trivial _ 1)).conjugate.tensorProduct
        (trivial (SULieAlgebra 2 ℂ) 2)).representationMatrix (X, W) i j := by
  rw [representationMatrix_oneGeneration_natAdd_natAdd, representationMatrix_tensorProduct,
    representationMatrix_tensorProduct, representationMatrix_conjugate,
    representationMatrix_conjugate, defining_representationMatrix,
    GaugeAlgebra.inclStandardModel_fst, val_toLieHom, representationMatrix_fourColorRepresentation,
    GaugeAlgebra.inclStandardModel_snd_snd, map_zero, zero_smul, add_zero, zero_smul,
    representationMatrix_zero]
  rfl

/-- The hypercharge generator of the Standard Model acts on each fermion of the Pati–Salam model
  by its hypercharge `Y = T_3R + (B - L) / 2`. -/
lemma representationMatrix_oneGeneration_inclStandardModel_eq_smul_diagonal_hypercharge
    (y : U1LieAlgebra) :
    oneGeneration.representationMatrix (GaugeAlgebra.inclStandardModel (0, 0, y)) =
      U1LieAlgebra.toReal y • Matrix.diagonal fun i => (hypercharge i : ℂ) := by
  have hne (i j : Fin (4 * 2)) : Fin.castAdd (4 * 2) i ≠ Fin.natAdd (4 * 2) j :=
    finSumFinEquiv.injective.ne Sum.inl_ne_inr
  refine Matrix.ext fun i j => ?_
  refine Fin.addCases (m := 4 * 2) (n := 4 * 2) (fun i => ?_) (fun i => ?_) i <;>
  refine Fin.addCases (m := 4 * 2) (n := 4 * 2) (fun j => ?_) (fun j => ?_) j <;>
  obtain ⟨⟨p, k⟩, rfl⟩ := (finProdFinEquiv (m := 3 + 1) (n := 2)).surjective i <;>
  obtain ⟨⟨q, l⟩, rfl⟩ := (finProdFinEquiv (m := 3 + 1) (n := 2)).surjective j
  · simp only [representationMatrix_oneGeneration_castAdd_castAdd,
      representationMatrix_tensorProduct_apply, GaugeAlgebra.inclStandardModel_fst,
      GaugeAlgebra.inclStandardModel_snd_fst, defining_representationMatrix, val_toLieHom,
      representationMatrix_fourColorRepresentation, representationMatrix_zero, zero_add,
      Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, Matrix.zero_apply, mul_zero,
      add_zero, Fin.castAdd_inj, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, hypercharge_castAdd]
    split_ifs <;> simp_all
  · rw [representationMatrix_oneGeneration_castAdd_natAdd, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ (hne _ _), smul_zero]
  · rw [representationMatrix_oneGeneration_natAdd_castAdd, Matrix.smul_apply,
      Matrix.diagonal_apply_ne _ (hne _ _).symm, smul_zero]
  · simp only [representationMatrix_oneGeneration_natAdd_natAdd,
      representationMatrix_tensorProduct_apply, GaugeAlgebra.inclStandardModel_fst,
      GaugeAlgebra.inclStandardModel_snd_snd, defining_representationMatrix, val_toLieHom,
      representationMatrix_fourColorRepresentation, representationMatrix_zero, zero_add,
      representationMatrix_conjugate, Matrix.neg_apply, Matrix.transpose_apply,
      SULieAlgebra.val_diagonal, Submodule.coe_smul_of_tower, Matrix.smul_apply,
      Matrix.diagonal_apply, Matrix.one_apply, Fin.natAdd_inj, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq, hypercharge_natAdd]
    split_ifs <;> simp_all
    ring

end PatiSalam
