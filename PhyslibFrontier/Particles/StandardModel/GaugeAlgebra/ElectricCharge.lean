/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.PauliBasis
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
/-!

# The electric charge generator of the Standard Model gauge algebra

## i. Overview

The electric charge is `Q = T₃ + Y`. The third generator of weak isospin is `T₃ = σ3 / 2`.
The hypercharge generator is `Y`. Lean labels the Pauli basis from `0`. The third Pauli matrix
`σ3` is the basis element `pauliBasis 2`. The hypercharge is normalized as in
`StandardModel.hypercharge`. Baez and Huerta use a hypercharge twice this one. They write
`Q = I₃ + Y / 2`.

The electric charge generates the electromagnetic `U(1)`. In Physlib this group is
`StandardModel.GaugeGroupI.electromagnetismU1`. This link is not yet proved in Lean. The Higgs
vacuum leaves the electric charge unbroken. Its gauge boson is the photon.

## ii. Key results

- `StandardModel.GaugeAlgebra.electricCharge` : the electric charge generator `Q = T₃ + Y`.
- `StandardModel.GaugeAlgebra.val_electricCharge_snd_fst` : its weak isospin part is
  `T₃ = diag(1/2, -1/2)`.

## iii. Table of contents

- A. The electric charge generator

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.3.3 (the
  electromagnetic `U(1)` inside the electroweak group, given by the Gell-Mann–Nishijima formula),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS3. [ref: baez_guts_notes]
* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the electric charge `Q = T³ + Y` in the Glashow-Weinberg-Salam
  theory). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace StandardModel

namespace GaugeAlgebra

open SULieAlgebra PauliMatrix

/-!

## A. The electric charge generator

-/

/-- The electric charge generator `Q = T₃ + Y` of the Standard Model gauge algebra. The third
  weak isospin generator is `T₃ = σ3 / 2`. The third Pauli matrix `σ3` is `pauliBasis 2`. The
  hypercharge generator `Y` is `1`. -/
noncomputable def electricCharge : GaugeAlgebra :=
  (0, (1 / 2 : ℝ) • pauliBasis 2, U1LieAlgebra.toReal.symm 1)

/-- The electric charge generator has no color part. -/
@[simp]
lemma electricCharge_fst : electricCharge.1 = 0 := rfl

/-- The weak isospin part of the electric charge generator is `T₃ = σ3 / 2`. The third Pauli
  matrix `σ3` is `pauliBasis 2`. -/
@[simp]
lemma electricCharge_snd_fst : electricCharge.2.1 = (1 / 2 : ℝ) • pauliBasis 2 := rfl

/-- The weak isospin part of the electric charge generator is the matrix
  `T₃ = diag(1/2, -1/2)`. -/
lemma val_electricCharge_snd_fst : electricCharge.2.1.1 = !![1 / 2, 0; 0, -1 / 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliMatrix_inr_two]
  ring

/-- The hypercharge part of the electric charge generator is the hypercharge generator `1`. -/
@[simp]
lemma toReal_electricCharge_snd_snd : U1LieAlgebra.toReal electricCharge.2.2 = 1 := rfl

end GaugeAlgebra

end StandardModel
