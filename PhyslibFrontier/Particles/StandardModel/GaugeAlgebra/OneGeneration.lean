/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
public import PhyslibFrontier.Particles.StandardModel.Hypercharge
public import PhyslibFrontier.QFT.FermionRepresentation.AddOfCommute
public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.OfCharges
/-!

# The Standard Model gauge algebra acting on one generation of fermions

## i. Overview

The Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` acts on the `15` left-handed Weyl fermions
of one generation,
`(3, 2)_{1/6} ⊕ (3̄, 1)_{-2/3} ⊕ (3̄, 1)_{1/3} ⊕ (1, 2)_{-1/2} ⊕ (1, 1)_{1}`, written
`(color, weak)_hypercharge`. A generator acts by its color and weak matrix, from
`StandardModel.colorWeakRepresentation`, plus its `u(1)` component times the diagonal matrix of
the hypercharges, `StandardModel.hypercharge`. The two commute, so this is a representation.

The action is faithful: different generators act differently on the fermions. The positron `e^c`
feels only hypercharge, so the action on it determines the `u(1)` component of a generator. The
action on the quark doublet `Q` then determines its `su(3) ⊕ su(2)` component.

## ii. Key results

- `StandardModel.oneGeneration` : the Standard Model gauge algebra acting on one generation.
- `StandardModel.representationMatrix_oneGeneration` : the matrix by which a generator acts.
- `StandardModel.representationMatrix_oneGeneration_eq_smul_diagonal_hypercharge` : the
  hypercharge generator acts on each fermion by its hypercharge.
- `StandardModel.representationMatrix_oneGeneration_last_last` : a generator acts on the positron
  by its `u(1)` component.
- `StandardModel.injective_toLieHom_oneGeneration` : the action is faithful.

## iii. Table of contents

- A. The action of the Standard Model gauge algebra

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4, Table 1 (the
  representations of the fermions of one generation),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the Standard Model fermions are the matter on which the gauge algebra acts,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace StandardModel

open FermionRepresentation

/-!

## A. The action of the Standard Model gauge algebra

-/

/-- The Standard Model gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` acting on one generation of fermions,
  `(3, 2)_{1/6} ⊕ (3̄, 1)_{-2/3} ⊕ (3̄, 1)_{1/3} ⊕ (1, 2)_{-1/2} ⊕ (1, 1)_{1}`. The color and weak
  generators act through `colorWeakRepresentation`, and hypercharge acts with the charges
  `hypercharge`. -/
noncomputable def oneGeneration : FermionRepresentation GaugeAlgebra 15 :=
  (colorWeakRepresentation.comp ((LieHom.fst ℝ (SULieAlgebra 3 ℂ)
      (SULieAlgebra 2 ℂ × U1LieAlgebra)).prod ((LieHom.fst ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
        (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra))))).addOfCommute
    ((ofCharges hypercharge sum_hypercharge_eq_zero).comp
      ((LieHom.snd ℝ (SULieAlgebra 2 ℂ) U1LieAlgebra).comp
        (LieHom.snd ℝ (SULieAlgebra 3 ℂ) (SULieAlgebra 2 ℂ × U1LieAlgebra))))
    (fun _ _ =>
      ((commute_diagonal_hypercharge_representationMatrix_colorWeakRepresentation _).symm.smul_right
        _))

/-- On one generation, the generator `a` acts by the color and weak matrix of `(a.1, a.2.1)` plus
  its `u(1)` component `a.2.2` times the diagonal matrix of the hypercharges. -/
lemma representationMatrix_oneGeneration (a : GaugeAlgebra) :
    oneGeneration.representationMatrix a =
      colorWeakRepresentation.representationMatrix (a.1, a.2.1) +
        U1LieAlgebra.toReal a.2.2 • Matrix.diagonal fun i => (hypercharge i : ℂ) := rfl

/-- A generator with no hypercharge component acts on one generation by its color and weak
  matrix. -/
lemma representationMatrix_oneGeneration_eq_colorWeakRepresentation (X : SULieAlgebra 3 ℂ)
    (W : SULieAlgebra 2 ℂ) :
    oneGeneration.representationMatrix (X, W, 0) =
      colorWeakRepresentation.representationMatrix (X, W) := by
  rw [representationMatrix_oneGeneration, map_zero, zero_smul, add_zero]

/-- The hypercharge generator, with no color or weak component, acts on each fermion of one
  generation by its hypercharge. -/
lemma representationMatrix_oneGeneration_eq_smul_diagonal_hypercharge (y : U1LieAlgebra) :
    oneGeneration.representationMatrix (0, 0, y) =
      U1LieAlgebra.toReal y • Matrix.diagonal fun i => (hypercharge i : ℂ) := by
  rw [representationMatrix_oneGeneration]
  exact (congrArg (· + _) (representationMatrix_zero _)).trans (zero_add _)

/-- The positron `e^c`, the last fermion of the generation, feels only hypercharge, and its
  hypercharge is `1`. So the generator `a` acts on it by its `u(1)` component `a.2.2`. -/
lemma representationMatrix_oneGeneration_last_last (a : GaugeAlgebra) :
    oneGeneration.representationMatrix a (Fin.last 14) (Fin.last 14) =
      U1LieAlgebra.toReal a.2.2 := by
  rw [representationMatrix_oneGeneration, Matrix.add_apply,
    representationMatrix_colorWeakRepresentation_last_last, Matrix.smul_apply,
    Matrix.diagonal_apply_eq, hypercharge_last]
  simp

/-- The Standard Model gauge algebra acts faithfully on one generation: different generators act
  differently on the fermions. -/
lemma injective_toLieHom_oneGeneration : Function.Injective oneGeneration.toLieHom := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨X, W, y⟩ ha
  have hM : oneGeneration.representationMatrix (X, W, y) = 0 := by
    rw [← val_toLieHom, ha]
    rfl
  have hy : y = 0 := by
    have h := representationMatrix_oneGeneration_last_last (X, W, y)
    rw [hM, Matrix.zero_apply, eq_comm, Complex.ofReal_eq_zero] at h
    exact U1LieAlgebra.toReal.map_eq_zero_iff.mp h
  subst hy
  have hcw : colorWeakRepresentation.representationMatrix (X, W) = 0 := by
    simpa [representationMatrix_oneGeneration] using hM
  have hXW : ((defining 3).tensorProduct (defining 2)).representationMatrix (X, W) = 0 := by
    ext i j
    rw [← representationMatrix_colorWeakRepresentation_castAdd_castAdd, hcw, Matrix.zero_apply,
      Matrix.zero_apply]
  have h0 := injective_toLieHom_tensorProduct_defining (n := 3) (m := 2) (by norm_num)
    (by norm_num) (a₁ := (X, W)) (a₂ := 0) (Subtype.ext (by rw [val_toLieHom, hXW, map_zero]; rfl))
  rw [Prod.mk_eq_zero] at h0
  rw [h0.1, h0.2]
  rfl

end StandardModel
