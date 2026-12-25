/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.HalfBaryonMinusLepton
public import PhyslibFrontier.QFT.FermionRepresentation.AddOfCommute
public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.DirectSum
public import PhyslibFrontier.QFT.FermionRepresentation.OfCharges
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# The four colors of the Pati–Salam model

## i. Overview

The Pati–Salam model treats lepton number as a fourth color. The four colors are the three quark
colors, followed by the lepton color. The color `su(3)` of the Standard Model acts on the three
quark colors and leaves the lepton color alone. A `u(1)` acts on the four colors with the charges
`(B - L) / 2`, half the baryon number minus the lepton number. Together they act on the four
colors as `3_{1/6} ⊕ 1_{-1/2}`.

## ii. Key results

- `PatiSalam.fourColorRepresentation` : `su(3) ⊕ u(1)` acting on the four colors.
- `PatiSalam.representationMatrix_fourColorRepresentation` : the matrix by which a generator acts.

## iii. Table of contents

- A. The action on the four colors

## iv. References

* J. C. Pati and A. Salam, Lepton number as the fourth "color", Phys. Rev. D 10 (1974) 275–289,
  abstract on page 275 (the original paper of the model),
  https://doi.org/10.1103/PhysRevD.10.275 [ref: pati_salam_1974]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the map
  `(α, h) ↦ diag(α h, α⁻³)` of `U(1) × SU(3)` into `SU(4)`),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]

-/

@[expose] public section

namespace PatiSalam

open FermionRepresentation

/-!

## A. The action on the four colors

-/

/-- The color `su(3)` and a `u(1)` acting on the four Pati–Salam colors, `3_{1/6} ⊕ 1_{-1/2}`. The
  three quark colors are in the defining representation of `su(3)`, and the lepton color is a
  singlet. The `u(1)` acts with the charges `(B - L) / 2`. The four colors are those of Pati and
  Salam (1974). -/
noncomputable def fourColorRepresentation :
    FermionRepresentation (SULieAlgebra 3 ℂ × U1LieAlgebra) 4 :=
  (((defining 3).directSum (trivial _ 1)).comp
      (LieHom.fst ℝ (SULieAlgebra 3 ℂ) U1LieAlgebra)).addOfCommute
    ((ofCharges halfBaryonMinusLepton sum_halfBaryonMinusLepton_eq_zero).comp
      (LieHom.snd ℝ (SULieAlgebra 3 ℂ) U1LieAlgebra))
    (fun a b => by
      rw [representationMatrix_comp, representationMatrix_comp, representationMatrix_ofCharges,
        halfBaryonMinusLepton_eq_append]
      exact (commute_diagonal_append_representationMatrix_directSum _ _
        (Matrix.scalar_commute _ (Commute.all _) _)
        (Matrix.scalar_commute _ (Commute.all _) _)).symm.smul_right _)

/-- On the four colors, the generator `x` acts by its `su(3)` matrix on the three quark colors,
  plus its `u(1)` component times the diagonal matrix of the charges `(B - L) / 2`. -/
lemma representationMatrix_fourColorRepresentation (x : SULieAlgebra 3 ℂ × U1LieAlgebra) :
    fourColorRepresentation.representationMatrix x =
      ((defining 3).directSum (trivial _ 1)).representationMatrix x.1 +
        U1LieAlgebra.toReal x.2 • Matrix.diagonal fun i => (halfBaryonMinusLepton i : ℂ) := rfl

end PatiSalam
