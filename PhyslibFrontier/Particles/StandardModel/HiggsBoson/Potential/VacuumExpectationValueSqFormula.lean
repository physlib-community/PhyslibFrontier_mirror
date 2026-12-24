/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Dimension
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Potential.QuarticCouplingDimension
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Potential.SquaredMassParameterDimension
public import Physlib.Units.WithDim.Basic

/-!
# The relation between the vacuum expectation value and the Higgs potential parameters

The relation `v² = μ² / λ` between the squared vacuum expectation value and the Higgs potential
parameters, and its dimensional correctness.

## i. Overview

The classical Higgs potential has vacuum expectation value `v = √(μ² / λ)`, where `μ²` is the
squared mass parameter and `λ` is the quartic coupling. The relation `v² = μ² / λ` is
`VacuumExpectationValueSqFormula`. With the reduced Planck constant `Constants.ℏ` and the speed
of light `c` kept, `v²` has dimension `(√(Constants.ℏ * c) / L)²`, `μ²` has dimension `L⁻²` and
`λ` has dimension `(Constants.ℏ * c)⁻¹`. The file proves the relation dimensionally correct.

## ii. Key results

- `StandardModel.HiggsField.Potential.VacuumExpectationValueSqFormula` : the relation
  `v² = μ² / λ` between the squared vacuum expectation value and the potential parameters.
- `StandardModel.HiggsField.Potential.vacuumExpectationValueSqFormula_iff` : the relation as an
  equivalence, for rewriting.
- `StandardModel.HiggsField.Potential.vacuumExpectationValueSqFormula_isDimensionallyCorrect` :
  the relation `v² = μ² / λ` is dimensionally correct.

## iii. Table of contents

- A. The relation and its dimensional correctness

## iv. References

* Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, section 1.1.2, equations (1.31) and (1.32). They give the Higgs potential and the
  vacuum expectation value `v = (-μ² / λ)^(1/2)`. Djouadi's `μ²` is minus the `μ²` here.
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>. [ref: djouadi2008_anatomy]

-/
@[expose] public section

open Dimension NNReal LTMCTUnitChoices

namespace StandardModel

namespace HiggsField

namespace Potential

/-!

## A. The relation and its dimensional correctness

-/

/-- The relation `v2 = mu2 / lam`, i.e. `v² = μ² / λ`, between the squared vacuum expectation
  value `v2`, the squared mass parameter `mu2` and the quartic coupling `lam`. The squared vacuum
  expectation value `v2` has dimension `(√(Constants.ℏ * c) / L)²`. The squared mass parameter
  `mu2` has dimension `L⁻²`. The quartic coupling `lam` has dimension `(Constants.ℏ * c)⁻¹`.
  This form is stated on `WithDim` quantities so that the relation can be proved dimensionally
  correct and linked to the vacuum expectation value. The relation is Djouadi, section 1.1.2,
  equation (1.32), where `μ²` has the opposite sign. -/
def VacuumExpectationValueSqFormula
    (mu2 : WithDim squaredMassParameterDimension ℝ)
    (lam : WithDim quarticCouplingDimension ℝ)
    (v2 : WithDim (HiggsField.dimension * HiggsField.dimension) ℝ) : Prop :=
  v2.val = mu2.val / lam.val

/-- The relation between the squared vacuum expectation value `v2`, the squared mass parameter
  `mu2` and the quartic coupling `lam`, as an equivalence, for rewriting. -/
lemma vacuumExpectationValueSqFormula_iff
    (mu2 : WithDim squaredMassParameterDimension ℝ)
    (lam : WithDim quarticCouplingDimension ℝ)
    (v2 : WithDim (HiggsField.dimension * HiggsField.dimension) ℝ) :
    VacuumExpectationValueSqFormula mu2 lam v2 ↔ v2.val = mu2.val / lam.val :=
  Iff.rfl

/-- The relation between the squared vacuum expectation value, the squared mass parameter and the
  quartic coupling, `v² = μ² / λ`, is dimensionally correct. -/
lemma vacuumExpectationValueSqFormula_isDimensionallyCorrect :
    IsDimensionallyCorrect VacuumExpectationValueSqFormula := by
  simp only [isDimensionallyCorrect_fun_iff, funext_iff, UnitDependent.scaleUnit_apply_fun,
    UnitDependent.scaleUnit_apply_fun_left, vacuumExpectationValueSqFormula_iff,
    WithDim.val_div_val, WithDim.div_scaleUnit, eq_iff_iff]
  intros
  rw [WithDim.scaleUnit_val_eq_scaleUnit_val_of_dim_eq]

end Potential

end HiggsField

end StandardModel
