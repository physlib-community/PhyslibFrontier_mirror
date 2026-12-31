/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
/-!

# Coupled harmonic oscillators

## i. Overview

A system of coupled harmonic oscillators has finitely many degrees of freedom, indexed by `ι`.
Each has a mass `m i`, and the potential energy `½ ∑ K i j xᵢ xⱼ` is given by a symmetric
stiffness matrix `K`. The off-diagonal entries of `K` couple the oscillators.

## ii. Key results

- `ClassicalMechanics.CoupledOscillators` : masses and stiffness matrix of coupled oscillators.

## iii. Table of contents

- A. Masses and stiffness matrix

## iv. References

* L. D. Landau and E. M. Lifshitz, Mechanics, 3rd ed., section 23 (oscillations of systems
  with more than one degree of freedom). [ref: landau_mechanics]

-/

@[expose] public section

namespace ClassicalMechanics

/-!

## A. Masses and stiffness matrix

-/

/-- Coupled harmonic oscillators indexed by `ι`, with a positive mass for each oscillator and a
symmetric stiffness matrix giving the potential energy `½ ∑ K i j xᵢ xⱼ`. -/
structure CoupledOscillators (ι : Type*) where
  /-- The mass of each oscillator. -/
  m : ι → ℝ
  /-- The stiffness matrix, the second derivatives of the potential energy. -/
  K : Matrix ι ι ℝ
  m_pos : ∀ i, 0 < m i
  K_isSymm : K.IsSymm

namespace CoupledOscillators

variable {ι : Type*} (C : CoupledOscillators ι)

/-- The stiffness matrix of coupled oscillators is symmetric. -/
lemma K_comm (i j : ι) : C.K i j = C.K j i := C.K_isSymm.apply j i

end CoupledOscillators

end ClassicalMechanics
