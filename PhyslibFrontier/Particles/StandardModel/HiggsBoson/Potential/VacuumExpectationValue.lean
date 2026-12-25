/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Particles.StandardModel.HiggsBoson.Potential
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Dimension
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Potential.QuarticCouplingDimension
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Potential.SquaredMassParameterDimension
public import PhyslibFrontier.Particles.StandardModel.HiggsBoson.Potential.VacuumExpectationValueSqFormula
public import Physlib.Units.WithDim.Basic

/-!
# The vacuum expectation value of the Higgs potential

The vacuum expectation value `v = √(μ² / λ)` of the classical Higgs potential.

## i. Overview

Physlib's `HiggsField.Potential` is the classical Higgs potential
`V(Φ) = -μ² |Φ|² + λ |Φ|⁴`, with mass parameter `μ² = P.μ2` and quartic coupling `λ = P.𝓵`.
When `μ² ≥ 0` and `λ > 0`, it is minimized at `|Φ|² = μ² / (2 λ)`. The vacuum expectation value
is `v = √(μ² / λ)`, so that the minimizing field value has squared norm `v² / 2`.

Here `Constants.ℏ` is the reduced Planck constant and `c` is the speed of light. The vacuum
expectation value `v` has dimension `√(Constants.ℏ * c) / L`, so `v²` has dimension
`(√(Constants.ℏ * c) / L)²`. The quartic coupling `λ` has dimension `(Constants.ℏ * c)⁻¹`, and
the squared mass parameter `μ²` has dimension `L⁻²`. The named dimensions are
`StandardModel.HiggsField.dimension`, `StandardModel.HiggsField.Potential.quarticCouplingDimension`
and `StandardModel.HiggsField.Potential.squaredMassParameterDimension`. The file
`VacuumExpectationValueSqFormula.lean` states the relation `v² = μ² / λ` and proves it
dimensionally correct.

## ii. Key results

- `Potential.vacuumExpectationValue` : the vacuum expectation value `v = √(μ² / λ)`.
- `Potential.vacuumExpectationValue_sq` : `v² = μ² / λ`.
- `Potential.vacuumExpectationValue_sq_div_two` : `v² / 2 = μ² / (2 λ)`.
- `Potential.vacuumExpectationValue_pos` : for `μ² > 0` and `λ > 0`, `v > 0`.
- `Potential.isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two` : for `μ² ≥ 0` and
  `λ > 0`, the minimizers of the potential are the Higgs fields with `|Φ|² = v² / 2`.
- `Potential.isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two` : for `μ² ≥ 0` and
  `λ > 0`, the constant Higgs field `(0, √(v² / 2))` is a minimizer of the potential.
- `Potential.vacuumExpectationValueSqFormula_vacuumExpectationValue` : for `μ² ≥ 0` and
  `λ > 0`, the vacuum expectation value satisfies the dimensionful relation `v² = μ² / λ`.

## iii. Table of contents

- A. The vacuum expectation value
- B. The minimizing Higgs field

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.1 (the Higgs potential and its minimum). [ref: peskin_schroeder_qft]
* Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, section 1.1.2, equations (1.31) and (1.32). They give the Higgs potential and the
  Higgs doublet `(0, v / √2)` in the vacuum, with `v = (-μ² / λ)^(1/2)`. Djouadi's `μ²` is minus
  the `μ²` here.
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS2>. [ref: djouadi2008_anatomy]

-/

@[expose] public section

noncomputable section

namespace StandardModel

namespace HiggsField

namespace Potential

/-!

## A. The vacuum expectation value

-/

/-- The vacuum expectation value `v = √(μ² / λ)` of the Higgs potential `P`, where `μ² = P.μ2`
  is the squared mass parameter and `λ = P.𝓵` is the quartic coupling. For `μ² ≥ 0` and `λ > 0`,
  the minimum of the potential is at `|Φ|² = μ² / (2 λ) = v² / 2`, where `Φ` is the Higgs field.
  This is Djouadi, section 1.1.2, equation (1.32), where `μ²` has the opposite sign. -/
def vacuumExpectationValue (P : Potential) : ℝ := Real.sqrt (P.μ2 / P.𝓵)

/-- For `μ² ≥ 0` and `λ > 0`, the square of the vacuum expectation value is `v² = μ² / λ`. -/
lemma vacuumExpectationValue_sq {P : Potential} (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) :
    P.vacuumExpectationValue ^ 2 = P.μ2 / P.𝓵 := by
  rw [vacuumExpectationValue, Real.sq_sqrt (div_nonneg hμ h𝓵.le)]

/-- For a squared mass parameter `P.μ2 > 0` and a quartic coupling `P.𝓵 > 0`, the vacuum
  expectation value of the Higgs potential `P` is positive, so the symmetry is spontaneously
  broken. -/
lemma vacuumExpectationValue_pos {P : Potential} (hμ : 0 < P.μ2) (h𝓵 : 0 < P.𝓵) :
    0 < P.vacuumExpectationValue := Real.sqrt_pos.mpr (div_pos hμ h𝓵)

/-- For `μ² ≥ 0` and `λ > 0`, half the squared vacuum expectation value is
  `v² / 2 = μ² / (2 λ)`. This is the squared norm of the Higgs field at the minimum of the
  potential. -/
lemma vacuumExpectationValue_sq_div_two {P : Potential} (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) :
    P.vacuumExpectationValue ^ 2 / 2 = P.μ2 / (2 * P.𝓵) := by
  rw [vacuumExpectationValue_sq hμ h𝓵]
  field_simp [h𝓵.ne']

/-- For `μ² ≥ 0` and `λ > 0`, the vacuum expectation value satisfies the dimensionful relation
  `v² = μ² / λ`. -/
lemma vacuumExpectationValueSqFormula_vacuumExpectationValue {P : Potential}
    (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) :
    VacuumExpectationValueSqFormula ⟨P.μ2⟩ ⟨P.𝓵⟩ ⟨P.vacuumExpectationValue ^ 2⟩ := by
  rw [vacuumExpectationValueSqFormula_iff]
  exact vacuumExpectationValue_sq hμ h𝓵

/-!

## B. The minimizing Higgs field

-/

/-- For a squared mass parameter `P.μ2 ≥ 0` and a quartic coupling `P.𝓵 > 0`, a Higgs field `φ`
  and a spacetime point `x` minimize the Higgs potential `P` exactly when the squared norm of
  `φ` at `x` is half the squared vacuum expectation value. -/
lemma isMinOn_iff_normSq_eq_vacuumExpectationValue_sq_div_two {P : Potential}
    (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) (φ : HiggsField) (x : SpaceTime) :
    IsMinOn (fun (φ, x) => P.toFun φ x) Set.univ (φ, x) ↔
      ‖φ‖_H^2 x = P.vacuumExpectationValue ^ 2 / 2 := by
  rw [P.isMinOn_iff_field_of_μSq_nonneg_𝓵_pos h𝓵 hμ, vacuumExpectationValue_sq_div_two hμ h𝓵]

/-- Let `μ²` be the squared mass parameter and `λ` the quartic coupling, with `μ² ≥ 0` and
  `λ > 0`. Let `v` be the vacuum expectation value. Then the constant Higgs field `Φ` with value
  `(0, √(v² / 2)) = (0, v / √2)` is a minimizer of the Higgs potential. Physlib's potential is
  minimized over pairs of a Higgs field and a spacetime point. The pair is taken at spacetime
  point `0`; this does not matter because the field is constant. -/
lemma isMinOn_const_ofReal_vacuumExpectationValue_sq_div_two {P : Potential}
    (hμ : 0 ≤ P.μ2) (h𝓵 : 0 < P.𝓵) :
    IsMinOn (fun (φ, x) => P.toFun φ x) Set.univ
      (HiggsField.const (HiggsVec.ofReal (P.vacuumExpectationValue ^ 2 / 2)),
        (0 : SpaceTime)) := by
  rw [P.isMinOn_iff_field_of_𝓵_pos h𝓵]
  left
  constructor
  · exact hμ
  · simp only [HiggsField.const_normSq, vacuumExpectationValue_sq_div_two hμ h𝓵]
    exact HiggsVec.ofReal_normSq (by positivity)

end Potential

end HiggsField

end StandardModel
