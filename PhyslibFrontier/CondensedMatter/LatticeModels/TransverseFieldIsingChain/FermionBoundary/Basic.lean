/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Fermion boundary conditions for the transverse-field Ising chain

## i. Overview

A fermion plane wave on a ring can return with either sign after one circuit.
We use representatives in the first full turn starting at zero and count sites
as `n + 1` to exclude the empty ring.

## ii. Key results

- `FermionBoundary.twist_le_pi` bounds the boundary phase angle.

## iii. Table of contents

- A. Boundary phase

## iv. References

* G. B. Mbeng, A. Russomanno and G. E. Santoro, The quantum Ising chain for beginners,
  Eqs. (39) and (40), <https://arxiv.org/pdf/2009.09208#page=12> and
  <https://arxiv.org/pdf/2009.09208#page=13>. [ref: mbeng_quantum_ising_chain]
-/

@[expose] public noncomputable section

namespace Physlib.CondensedMatter.TransverseFieldIsingChain

open Real

/-! ## A. Boundary phase -/

/-- Boundary condition for Jordan–Wigner fermions on a ring. -/
inductive FermionBoundary where
  /-- A fermion returns with unchanged phase. -/
  | periodic
  /-- A fermion returns with opposite sign. -/
  | antiperiodic

namespace FermionBoundary

/-- Sign acquired by a fermion crossing the boundary between the
last and first sites of the ring. -/
def boundarySign : FermionBoundary → ℂ
  | periodic => 1
  | antiperiodic => -1

/-- Phase angle accumulated by a plane wave in one circuit, modulo a full turn. -/
def twist : FermionBoundary → ℝ
  | periodic => 0
  | antiperiodic => π

variable (b : FermionBoundary)

lemma twist_nonneg : 0 ≤ b.twist := by
  cases b <;> simp [twist, pi_pos.le]

lemma twist_le_pi : b.twist ≤ π := by
  cases b <;> simp [twist, pi_pos.le]

end FermionBoundary

end Physlib.CondensedMatter.TransverseFieldIsingChain
