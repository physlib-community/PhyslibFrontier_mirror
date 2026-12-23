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

## ii. Key results

- `StandardModel.oneGeneration` : the Standard Model gauge algebra acting on one generation.
- `StandardModel.representationMatrix_oneGeneration` : the matrix by which a generator acts.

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

end StandardModel
