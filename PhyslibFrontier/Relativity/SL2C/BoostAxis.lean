/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.LorentzGroup.Boosts.Axis
public import PhyslibFrontier.Relativity.PauliMatrices.Basic
/-!

# Spin boosts along the coordinate axes

## i. Overview

Physlib's `Lorentz.SL2C.boostAxis i t ht` is the lift to `SL(2, ℂ)` of the boost along the
spatial axis `i`. Here `t` is a nonzero real parameter and `ht` the proof that `t ≠ 0`. Physlib
writes out its matrix separately for the `x`, `y` and `z` axes. In this module we write all three
as one formula, `((t + t⁻¹) / 2) + ((t - t⁻¹) / 2) σ_i`, with `σ_i` the Pauli matrix of the axis.
This is the analogue of the spin rotations `Lorentz.SL2C.rotationAxis`, which are
`cos (θ / 2) - I sin (θ / 2) σ_i`.

For `t = exp(-η / 2)` the lift is `cosh(η / 2) - sinh(η / 2) σ_i`, the exponential
`exp(-η σ_i / 2)`. This is the boost of rapidity `η` of a left-handed Weyl spinor, see
`lorentzAlgebra.exp_leftHandedWeylRepresentation_smul_boost`. So `t` is the exponential of minus
half the rapidity, `t = exp(-η / 2)`, just as spin rotations depend on the half angle `θ / 2`.

## ii. Key results

- `Lorentz.SL2C.coe_boostAxis_eq_smul_one_add_smul_pauliMatrix` : the lifted boost written with the
  Pauli matrix of its axis.

## iii. Table of contents

- A. The lifted boosts and the Pauli matrices

## iv. References

* Steane, An introduction to spinors, section III, equation (40), boosts of spinors as
  exponentials of half the rapidity times Pauli matrices.
  <https://ar5iv.labs.arxiv.org/html/1312.3824#S3.E40>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Lorentz.SL2C

open Complex

/-!

## A. The lifted boosts and the Pauli matrices

-/

/-- Physlib's lift of the boost along the axis `i`, with nonzero real parameter `t`, is
`((t + t⁻¹) / 2) + ((t - t⁻¹) / 2) σ_i`. Here `σ_i` is the Pauli matrix of that axis. This single
formula covers the three axes. -/
lemma coe_boostAxis_eq_smul_one_add_smul_pauliMatrix (i : Fin 3) (t : ℝ) (ht : t ≠ 0) :
    (boostAxis i t ht).1 = (((t : ℂ) + (t : ℂ)⁻¹) / 2) • 1 +
      (((t : ℂ) - (t : ℂ)⁻¹) / 2) • PauliMatrix.pauliMatrix (Sum.inr i) := by
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht
  ext j k
  match i with
  | 0 | 1 | 2 =>
    simp only [PauliMatrix.pauliMatrix_inr_zero, PauliMatrix.pauliMatrix_inr_one,
      PauliMatrix.pauliMatrix_inr_two]
    fin_cases j <;> fin_cases k <;> simp <;> field_simp <;> ring

end Lorentz.SL2C
