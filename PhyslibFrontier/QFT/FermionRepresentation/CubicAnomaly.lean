/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.Basic
/-!

# The cubic anomaly of a gauge algebra acting on Weyl fermions

## i. Overview

A gauge algebra acting on `n` left-handed Weyl fermions sends each generator `a` to its
representation matrix `T_a`. The cubic anomaly `tr (T_a {T_b, T_c})` is the group-theory factor
of the triangle diagram with three external gauge bosons `a`, `b` and `c`.

Physlib's `ACCSystem` treats anomalies only for `u(1)` charges. A `u(1)` acting by diagonal charges
`Qᵢ` that sum to zero is a representation on the fermions. Its cubic anomaly at the generator is
`2 Σ Qᵢ³`, so it vanishes exactly when the cubic anomaly cancellation condition `Σ Qᵢ³ = 0` holds.
The cubic anomaly here also covers non-abelian gauge algebras, such as `su(5)` or `so(10)`.

## ii. Key results

- `FermionRepresentation.cubicAnomaly` : the cubic anomaly `tr (T_a {T_b, T_c})`.
- `FermionRepresentation.cubicAnomaly_self` : with all three generators equal, it is
  `2 tr (T_a³)`.

## iii. Table of contents

- A. The cubic anomaly

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  anomaly freedom of the map `β` into `su(48)` is required,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] {n : ℕ}

/-!

## A. The cubic anomaly

-/

/-- The cubic anomaly `tr (T_a {T_b, T_c})` of the gauge algebra acting on the fermions, where
  `T_a` is the representation matrix of the generator `a`. It is the group-theory factor of the
  triangle diagram with external gauge bosons `a`, `b` and `c`. -/
noncomputable def cubicAnomaly (R : FermionRepresentation L n) (a b c : L) : ℂ :=
  (R.representationMatrix a * (R.representationMatrix b * R.representationMatrix c +
    R.representationMatrix c * R.representationMatrix b)).trace

/-- The cubic anomaly is symmetric in its last two gauge bosons. -/
lemma cubicAnomaly_comm (R : FermionRepresentation L n) (a b c : L) :
    R.cubicAnomaly a b c = R.cubicAnomaly a c b := by
  rw [cubicAnomaly, cubicAnomaly, add_comm]

/-- With all three gauge bosons equal to `a`, the cubic anomaly is `2 tr (T_a³)`, where `T_a` is
  the representation matrix of `a`. -/
lemma cubicAnomaly_self (R : FermionRepresentation L n) (a : L) :
    R.cubicAnomaly a a a = 2 * (R.representationMatrix a ^ 3).trace := by
  rw [cubicAnomaly, mul_add, Matrix.trace_add, pow_three, two_mul]

end FermionRepresentation
