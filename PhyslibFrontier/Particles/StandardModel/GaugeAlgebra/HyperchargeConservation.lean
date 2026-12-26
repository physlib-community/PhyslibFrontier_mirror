/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
public import PhyslibFrontier.QFT.FermionRepresentation.Basic
/-!

# Hypercharge conservation in representations of the Standard Model gauge algebra

## i. Overview

The hypercharge generator commutes with every generator of the Standard Model gauge algebra
`su(3) ⊕ su(2) ⊕ u(1)`. So emitting a gluon, a weak boson or the hypercharge boson never changes
the hypercharge of a fermion. In any representation on fermions, a generator then has no matrix
elements between fermions of different hypercharges.

## ii. Key results

- `StandardModel.GaugeAlgebra.representationMatrix_apply_eq_zero_of_hypercharge_ne` : no generator
  mixes fermions of different hypercharges.

## iii. Table of contents

- A. No mixing between different hypercharges

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 2.4, Table 1 (each
  multiplet of color and weak isospin has a single hypercharge),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S2.SS4. [ref: baez_guts_notes]

-/

@[expose] public section

namespace StandardModel.GaugeAlgebra

/-!

## A. No mixing between different hypercharges

-/

/-- No Standard Model generator mixes fermions of different hypercharges, since hypercharge commutes
  with every generator. Here `q i` is the hypercharge of the fermion `i`. -/
lemma representationMatrix_apply_eq_zero_of_hypercharge_ne {n : ℕ}
    (R : FermionRepresentation GaugeAlgebra n) {q : Fin n → ℝ}
    (hq : ∀ y, R.representationMatrix (0, 0, y) =
      U1LieAlgebra.toReal y • Matrix.diagonal fun i => (q i : ℂ))
    (a : GaugeAlgebra) {i j : Fin n} (h : q i ≠ q j) : R.representationMatrix a i j = 0 := by
  have hlie : ⁅((0, 0, U1LieAlgebra.toReal.symm 1) : GaugeAlgebra), a⁆ = 0 := by
    simp [LieAlgebra.Prod.bracket_apply, trivial_lie_zero]
  have hcomm := congrFun₂ (R.commute_representationMatrix_of_lie_eq_zero hlie).eq i j
  rw [hq, LinearEquiv.apply_symm_apply, one_smul, Matrix.diagonal_mul, Matrix.mul_diagonal,
    mul_comm, ← sub_eq_zero, ← mul_sub, mul_eq_zero, sub_eq_zero] at hcomm
  exact hcomm.resolve_right (Complex.ofReal_injective.ne h)

end StandardModel.GaugeAlgebra
