/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Particles.StandardModel.GaugeGroup.Basic
public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.Exponential
public import PhyslibFrontier.Mathematics.Groups.U1LieAlgebra.Exponential
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
/-!

# The exponential map of the Standard Model gauge algebra

## i. Overview

A generator `a = (X, W, y)` of the gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` gives an element of the
gauge group `SU(3) × SU(2) × U(1)`. This file defines this element, `GaugeAlgebra.exp a`. Its
color part is `exp(i X)`. Its weak isospin part is `exp(i W)`. Its hypercharge part is the phase
`exp(i y / 6)`.

The factor `1 / 6` comes from two normalizations of the hypercharge. In the gauge algebra the
hypercharge generator is `1`, and a field of hypercharge `Y` has the phase `exp(i y Y)`. The
hypercharge `Y` is normalized as in `StandardModel.hypercharge`. In Physlib's gauge group
`GaugeGroupI`, the phase `u` of the `U(1)` factor acts on such a field by its power `u ^ (6 Y)`.
The integer `6 Y` is `3` for the Higgs doublet. The phase `u = exp(i y / 6)` then gives
`u ^ (6 Y) = exp(i y Y)`.

## ii. Key results

- `GaugeAlgebra.exp` : the exponential map from the gauge algebra to the gauge group.
- `GaugeAlgebra.exp_add_smul` : the elements `exp (θ • a)`, with `θ` real, form a one-parameter
  subgroup.

## iii. Table of contents

- A. The exponential map
- B. One-parameter subgroups

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the gauge transformation of the Higgs doublet, with the `SU(2)` and
  `U(1)` parameters in one exponential). [ref: peskin_schroeder_qft]

-/

@[expose] public section

namespace StandardModel

namespace GaugeAlgebra

/-!

## A. The exponential map

-/

/-- The exponential map from the Standard Model gauge algebra to the gauge group. The generator
  `a` has color part `X = a.1`, weak isospin part `W = a.2.1` and hypercharge part `y = a.2.2`.
  It gives the group element `(exp(i X), exp(i W), exp(i y / 6))`. The factor `1 / 6` appears
  because the `U(1)` factor of `GaugeGroupI` acts on a field of hypercharge `Y` by its power
  `6 Y`. -/
noncomputable def exp (a : GaugeAlgebra) : GaugeGroupI :=
  (SULieAlgebra.exp a.1, SULieAlgebra.exp a.2.1, U1LieAlgebra.exp ((1 / 6 : ℝ) • a.2.2))

/-- The color part of the group element `exp a` is `exp(i X)`. Here `X = a.1` is the color part
  of the generator `a`. -/
@[simp]
lemma toSU3_exp (a : GaugeAlgebra) : GaugeGroupI.toSU3 (exp a) = SULieAlgebra.exp a.1 := rfl

/-- The weak isospin part of the group element `exp a` is `exp(i W)`. Here `W = a.2.1` is the
  weak isospin part of the generator `a`. -/
@[simp]
lemma toSU2_exp (a : GaugeAlgebra) : GaugeGroupI.toSU2 (exp a) = SULieAlgebra.exp a.2.1 := rfl

/-- The hypercharge part of the group element `exp a` is the phase `exp(i y / 6)`. Here
  `y = a.2.2` is the hypercharge part of the generator `a`. -/
@[simp]
lemma toU1_exp (a : GaugeAlgebra) :
    GaugeGroupI.toU1 (exp a) = U1LieAlgebra.exp ((1 / 6 : ℝ) • a.2.2) := rfl

/-- The zero generator gives the identity of the gauge group. -/
@[simp]
lemma exp_zero : exp 0 = 1 := by
  ext1 <;> simp

/-!

## B. One-parameter subgroups

-/

/-- For a generator `a` and real parameters `s` and `t`, the group elements obey
  `exp ((s + t) • a) = exp (s • a) * exp (t • a)`. So the elements `exp (θ • a)`, with `θ` real,
  form a one-parameter subgroup of the gauge group. -/
lemma exp_add_smul (s t : ℝ) (a : GaugeAlgebra) :
    exp ((s + t) • a) = exp (s • a) * exp (t • a) := by
  ext1
  · simp [SULieAlgebra.exp_add_smul]
  · simp [SULieAlgebra.exp_add_smul]
  · simp [add_smul, smul_add, U1LieAlgebra.exp_add]

end GaugeAlgebra

end StandardModel
