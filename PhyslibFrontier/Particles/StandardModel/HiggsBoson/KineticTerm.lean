/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.MinkowskiMatrix
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.CovariantDerivative
/-!

# The kinetic term of the Higgs field

## i. Overview

The kinetic term of the Higgs field `Φ` in the Lagrangian density is `(D_μ Φ)† (D^μ Φ)`. Here
`D_μ Φ` is the covariant derivative `HiggsField.covariantDerivative` in the gauge field `A`.
The Minkowski metric `η` is diagonal, with signature `(+, -, -, -)`. So the kinetic term is the
sum over `μ` of `η μ μ * ‖D_μ Φ‖²`.

On a constant Higgs field with value `φ`, the kinetic term is the sum over `μ` of
`η μ μ * ‖T_{A_μ} φ‖²`. Here `T_{A_μ}` is the action of the generator `A_μ` on the Higgs
doublet. This expression is quadratic in the gauge field and has no derivatives. It is a mass
term for the gauge bosons.

On the vacuum `(0, √(v² / 2))`, with vacuum expectation value `v`, this mass term is computed
explicitly. Let the generator `A_μ` have weak isospin part `∑ i, (w μ i / 2) • pauliBasis i`
and hypercharge part `y μ`. Then the kinetic term is `v² / 8` times the sum over `μ` of
`η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2)`. With the gauge couplings `g` and `g'`
written out, `w μ 0 = g W^1_μ`, `w μ 1 = g W^2_μ`, `w μ 2 = g W^3_μ` and `y μ = g' B_μ`. Lean
labels the Pauli matrices `σ1, σ2, σ3` from `0`, as `pauliBasis 0, pauliBasis 1, pauliBasis 2`.
The mass term is then
`v² / 8 * (g² W^1_μ W^{1 μ} + g² W^2_μ W^{2 μ} + (g W^3_μ - g' B_μ) (g W^{3 μ} - g' B^μ))`.

## ii. Key results

- `HiggsField.kineticTerm` : the kinetic term of the Higgs field.
- `HiggsField.kineticTerm_const` : on a constant Higgs field, the kinetic term is a mass term
  for the gauge field.
- `HiggsField.kineticTerm_const_ofReal_sq_div_two` : the mass term on the vacuum.

## iii. Table of contents

- A. The kinetic term
- B. The kinetic term of a constant Higgs field

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the kinetic term of the Higgs doublet on the vacuum, and the
  gauge boson mass terms). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.2 (the term `|D_μ Φ|²` on the vacuum, and the bilinear terms in the gauge
  fields), <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>.
  [ref: djouadi2008_anatomy]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace HiggsField

open HiggsVec SULieAlgebra minkowskiMatrix

/-!

## A. The kinetic term

-/

/-- The kinetic term `(D_μ Φ)† (D^μ Φ)` of the Higgs field `Φ` in the gauge field `A`. It is the
  sum over the Lorentz index `μ` of `η μ μ * ‖D_μ Φ‖²`. Here `η` is the Minkowski metric and
  `D_μ Φ` is the covariant derivative. -/
def kineticTerm (A : GaugeField) (Φ : HiggsField) : SpaceTime → ℝ := fun x =>
  ∑ μ, η μ μ * ‖covariantDerivative A μ Φ x‖ ^ 2

/-- At the spacetime point `x`, the kinetic term of the Higgs field `Φ` in the gauge field `A`
  is the sum over the Lorentz index `μ` of `η μ μ * ‖D_μ Φ‖²`. Here `η` is the Minkowski metric
  and `D_μ Φ` is the covariant derivative. -/
lemma kineticTerm_apply (A : GaugeField) (Φ : HiggsField) (x : SpaceTime) :
    kineticTerm A Φ x = ∑ μ, η μ μ * ‖covariantDerivative A μ Φ x‖ ^ 2 := rfl

/-- The kinetic term of the Higgs field is the squared norm of its covariant derivative in
  time, minus the squared norms of its covariant derivatives in the three space directions
  `i`. -/
lemma kineticTerm_eq_time_sub_space (A : GaugeField) (Φ : HiggsField) (x : SpaceTime) :
    kineticTerm A Φ x = ‖covariantDerivative A (Sum.inl 0) Φ x‖ ^ 2 -
      ∑ i, ‖covariantDerivative A (Sum.inr i) Φ x‖ ^ 2 := by
  simp [kineticTerm_apply, Fintype.sum_sum_type, inl_0_inl_0, inr_i_inr_i, sub_eq_add_neg]

/-!

## B. The kinetic term of a constant Higgs field

-/

/-- At the spacetime point `x`, the kinetic term of the constant Higgs field with value `φ` is
  the sum over the Lorentz index `μ` of `η μ μ * ‖T_{A_μ} φ‖²`. Here `η` is the Minkowski
  metric. The map `T_{A_μ}` is the action of the generator `A x μ` of the gauge field `A` on
  the Higgs doublet. This is a mass term for the gauge field. -/
lemma kineticTerm_const (A : GaugeField) (φ : HiggsVec) (x : SpaceTime) :
    kineticTerm A (const φ) x = ∑ μ, η μ μ * ‖gaugeAlgebraRepresentation (A x μ) φ‖ ^ 2 := by
  simp only [kineticTerm_apply, norm_covariantDerivative_const]

/-- The kinetic term on the vacuum is a mass term for the gauge field `A`. The vacuum is the
  constant Higgs field with value `ofReal (v ^ 2 / 2)`, where `v` is the vacuum expectation
  value. At the spacetime point `x` and for each Lorentz index `μ`, let the generator `A x μ`
  have color part `X μ`, weak isospin part `∑ i, (w μ i / 2) • pauliBasis i` and hypercharge
  part `y μ`. Then the kinetic term at `x` is `v ^ 2 / 8` times the sum over `μ` of
  `η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2)`. Here `η` is the Minkowski metric. -/
lemma kineticTerm_const_ofReal_sq_div_two (A : GaugeField) (v : ℝ) (x : SpaceTime)
    {X : Fin 1 ⊕ Fin 3 → SULieAlgebra 3 ℂ} {w : Fin 1 ⊕ Fin 3 → Fin 3 → ℝ}
    {y : Fin 1 ⊕ Fin 3 → ℝ}
    (hA : ∀ μ, A x μ = (X μ, ∑ i, (w μ i / 2) • pauliBasis i, U1LieAlgebra.toReal.symm (y μ))) :
    kineticTerm A (const (ofReal (v ^ 2 / 2))) x =
      v ^ 2 / 8 * ∑ μ, η μ μ * (w μ 0 ^ 2 + w μ 1 ^ 2 + (w μ 2 - y μ) ^ 2) := by
  rw [kineticTerm_const, Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [hA, norm_sq_gaugeAlgebraRepresentation_sum_pauliBasis_ofReal_sq_div_two]
  ring

end HiggsField

end StandardModel
