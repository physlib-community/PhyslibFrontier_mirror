/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.GellMann.SpecialCases
/-!

# The Pauli basis of `su(2)`

## i. Overview

The Lie algebra `su(2)`, in the hermitian presentation `SULieAlgebra 2 ℂ`, has the basis of the
three Pauli matrices. In Physlib's notation these are `σ1 = σ (Sum.inr 0)`, `σ2 = σ (Sum.inr 1)`
and `σ3 = σ (Sum.inr 2)`. This basis is Physlib's generalized Gell-Mann basis for `n = 2`, put in
the standard order by `GellMannIndex.equivTwo`.

The bracket of two elements `x` and `y` of `SULieAlgebra` is `⁅x, y⁆ = i (x y - y x)`, where `i`
is the imaginary unit. The Pauli matrices satisfy `σ1 σ2 - σ2 σ1 = 2 i σ3` (Nielsen and Chuang,
Exercise 2.40). So the basis elements have brackets
`⁅pauliBasis 0, pauliBasis 1⁆ = -2 • pauliBasis 2`, together with the cyclic permutations of
`0, 1, 2`.

## ii. Key results

- `SULieAlgebra.pauliBasis` : the basis of `su(2)` given by the Pauli matrices.
- `SULieAlgebra.lie_pauliBasis_zero_one`, `lie_pauliBasis_one_two`, `lie_pauliBasis_two_zero` :
  the brackets of the basis elements.

## iii. Table of contents

- A. The Pauli basis
- B. The brackets

## iv. References

* M. A. Nielsen and I. L. Chuang, Quantum Computation and Quantum Information, Section 2.1.3 (the
  Pauli matrices) and Exercise 2.40 (their commutation relations, such as
  `σ1 σ2 - σ2 σ1 = 2 i σ3`). [ref: nielsen_chuang_qci]

-/

@[expose] public section

namespace SULieAlgebra

open PauliMatrix

/-!

## A. The Pauli basis

-/

/-- The basis of `su(2)` whose elements are the Pauli matrices `σ1, σ2, σ3`, labelled
  `0, 1, 2`. -/
noncomputable def pauliBasis : Module.Basis (Fin 3) ℝ (SULieAlgebra 2 ℂ) :=
  gellMannBasis.reindex GellMannIndex.equivTwo

/-- The `i`-th element of the Pauli basis has as matrix the Pauli matrix `σ (Sum.inr i)`. -/
@[simp]
lemma pauliBasis_val (i : Fin 3) : (pauliBasis i).1 = σ (Sum.inr i) := by
  rw [pauliBasis, Module.Basis.reindex_apply, gellMannBasis_apply, gellMannMatrices_two]

/-!

## B. The brackets

-/

/-- Let `i`, `j` and `k` in `Fin 3` label three Pauli matrices. If their commutator is
  `σ (Sum.inr i) * σ (Sum.inr j) - σ (Sum.inr j) * σ (Sum.inr i) =
  (2 * Complex.I) • σ (Sum.inr k)`, then the bracket of the corresponding basis elements is
  `⁅pauliBasis i, pauliBasis j⁆ = -2 • pauliBasis k`. -/
lemma lie_pauliBasis_of_commutator {i j k : Fin 3}
    (h : σ (Sum.inr i) * σ (Sum.inr j) - σ (Sum.inr j) * σ (Sum.inr i) =
      (2 * Complex.I) • σ (Sum.inr k)) :
    ⁅pauliBasis i, pauliBasis j⁆ = (-2 : ℝ) • pauliBasis k := by
  have hI : Complex.I * (2 * Complex.I) = ((-2 : ℝ) : ℂ) := by
    push_cast
    linear_combination 2 * Complex.I_sq
  ext1
  rw [val_bracket, pauliBasis_val, pauliBasis_val, h, smul_smul, Submodule.coe_smul, pauliBasis_val,
    hI, Complex.coe_smul]

/-- The bracket `⁅pauliBasis 0, pauliBasis 1⁆ = -2 • pauliBasis 2`, which comes from
  `σ1 σ2 - σ2 σ1 = 2 i σ3`. -/
lemma lie_pauliBasis_zero_one : ⁅pauliBasis 0, pauliBasis 1⁆ = (-2 : ℝ) • pauliBasis 2 :=
  lie_pauliBasis_of_commutator σ1_σ2_commutator

/-- The bracket `⁅pauliBasis 1, pauliBasis 2⁆ = -2 • pauliBasis 0`, which comes from
  `σ2 σ3 - σ3 σ2 = 2 i σ1`. -/
lemma lie_pauliBasis_one_two : ⁅pauliBasis 1, pauliBasis 2⁆ = (-2 : ℝ) • pauliBasis 0 :=
  lie_pauliBasis_of_commutator σ2_σ3_commutator

/-- The bracket `⁅pauliBasis 2, pauliBasis 0⁆ = -2 • pauliBasis 1`, which comes from
  `σ3 σ1 - σ1 σ3 = 2 i σ2`. -/
lemma lie_pauliBasis_two_zero : ⁅pauliBasis 2, pauliBasis 0⁆ = (-2 : ℝ) • pauliBasis 1 :=
  lie_pauliBasis_of_commutator σ3_σ1_commutator

end SULieAlgebra
