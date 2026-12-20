/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.Basic
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
/-!

# The standard basis of the Standard Model gauge algebra

## i. Overview

The gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` has a standard basis of twelve generators: the eight
Gell-Mann matrices of `su(3)`, the three Pauli matrices of `su(2)`, and the hypercharge generator
`1` of `u(1)`. The first two come from Physlib's generalized Gell-Mann basis `gellMannBasis`, which
for `su(2)` is the Pauli matrices. The last is `U1LieAlgebra.basis`.

## ii. Key results

- `stdBasis` : the standard basis of the gauge algebra.

## iii. Table of contents

- A. The standard basis

## iv. References

* H. Georgi, Lie Algebras in Particle Physics, 2nd ed., Chapter 7 (`SU(3)` and the Gell-Mann
  matrices). [ref: georgi_lie_algebras]
* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 2.1.3 (the
  Pauli matrices). [ref: nielsen_chuang_qci]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.3.2 (hypercharge and
  `U(1)`), https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS3.SSS2. [ref: baez_guts_notes]

-/

@[expose] public section

namespace StandardModel

namespace GaugeAlgebra

open Module SULieAlgebra

/-!

## A. The standard basis

-/

/-- The standard basis of the gauge algebra: the Gell-Mann matrices of `su(3)`, the Pauli matrices
  of `su(2)`, and the hypercharge generator `1` of `u(1)`. -/
noncomputable def stdBasis : Basis (GellMannIndex 3 ⊕ GellMannIndex 2 ⊕ Fin 1) ℝ GaugeAlgebra :=
  gellMannBasis.prod (gellMannBasis.prod U1LieAlgebra.basis)

/-- The hypercharge generator has no `su(3)` part. -/
@[simp]
lemma stdBasis_inr_inr_fst (i : Fin 1) : (stdBasis (Sum.inr (Sum.inr i))).1 = 0 :=
  Basis.prod_apply_inr_fst _ _ _

/-- The hypercharge generator has no `su(2)` part. -/
@[simp]
lemma stdBasis_inr_inr_snd_fst (i : Fin 1) : (stdBasis (Sum.inr (Sum.inr i))).2.1 = 0 := by
  rw [stdBasis, Basis.prod_apply_inr_snd, Basis.prod_apply_inr_fst]

end GaugeAlgebra

end StandardModel
