/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
/-!

# Bosonic modes

## i. Overview

A single bosonic mode, such as one mode of a quantum field, is described by an annihilation
operator `a` and a creation operator `a†`. The operator `a†` is the adjoint of `a`, and they satisfy
the canonical commutation relation `[a, a†] = 1`.

These operators cannot be bounded, so they are not defined on every state of a Hilbert space. A
`BosonicMode` therefore acts on an inner product space `D` of states which both operators map into
itself. An example is the Schwartz functions of a harmonic oscillator.

A vacuum of the mode, the `a`-vacuum, is a normalised state `Ω` with `a Ω = 0`.

## ii. Key results

- `BosonicMode` : the operators `a` and `a†` of one bosonic mode.
- `BosonicMode.numberOperator` : the number operator `a† a`.
- `BosonicMode.inner_numberOperator` : the expectation value of `a† a` is `‖a ψ‖²`.
- `BosonicMode.IsVacuum` : a normalised state annihilated by `a`.
- `BosonicMode.IsVacuum.norm_creation_eq_one` : the one-quantum state `a† Ω` is normalised.

## iii. Table of contents

- A. Bosonic modes
- B. The number operator
- C. The vacuum

## iv. References

* T. Jacobson, Introduction to Quantum Fields in Curved Spacetime and the Hawking Effect,
  Section 5.1 (annihilation and creation operators of a mode),
  https://ar5iv.labs.arxiv.org/html/gr-qc/0308048#S5.SS1.
  [ref: jacobson2003_hawking]

-/

@[expose] public section

namespace QuantumMechanics

open scoped InnerProductSpace

/-!

## A. Bosonic modes

-/

/-- A single bosonic mode, given by an annihilation operator `a` and a creation operator `a†` on an
inner product space `D` of states. The operator `a†` is the adjoint of `a` there, and
`[a, a†] = 1`. -/
structure BosonicMode (D : Type*) [NormedAddCommGroup D] [InnerProductSpace ℂ D] where
  /-- The annihilation operator `a`. -/
  annihilation : Module.End ℂ D
  /-- The creation operator `a†`. -/
  creation : Module.End ℂ D
  /-- The creation operator is the adjoint of the annihilation operator, `⟨a ψ, φ⟩ = ⟨ψ, a† φ⟩`. -/
  inner_annihilation_left' : ∀ ψ φ : D, ⟪annihilation ψ, φ⟫_ℂ = ⟪ψ, creation φ⟫_ℂ
  /-- The canonical commutation relation `[a, a†] = 1`. -/
  commutation_relation' : annihilation * creation - creation * annihilation = 1

namespace BosonicMode

variable {D : Type*} [NormedAddCommGroup D] [InnerProductSpace ℂ D] (m : BosonicMode D)

/-- The creation operator is the adjoint of the annihilation operator, `⟨a ψ, φ⟩ = ⟨ψ, a† φ⟩`. -/
lemma inner_annihilation_left (ψ φ : D) : ⟪m.annihilation ψ, φ⟫_ℂ = ⟪ψ, m.creation φ⟫_ℂ :=
  m.inner_annihilation_left' ψ φ

/-- The annihilation operator is the adjoint of the creation operator, `⟨a† ψ, φ⟩ = ⟨ψ, a φ⟩`. -/
lemma inner_creation_left (ψ φ : D) : ⟪m.creation ψ, φ⟫_ℂ = ⟪ψ, m.annihilation φ⟫_ℂ := by
  rw [← inner_conj_symm, ← m.inner_annihilation_left, inner_conj_symm]

/-- The canonical commutation relation `[a, a†] = 1`. -/
lemma commutation_relation : m.annihilation * m.creation - m.creation * m.annihilation = 1 :=
  m.commutation_relation'

/-- The canonical commutation relation on a state, `a a† ψ = a† a ψ + ψ`. -/
lemma annihilation_creation_apply (ψ : D) :
    m.annihilation (m.creation ψ) = m.creation (m.annihilation ψ) + ψ :=
  sub_eq_iff_eq_add'.1 (LinearMap.congr_fun m.commutation_relation ψ)

/-!

## B. The number operator

-/

/-- The number operator `a† a`, which counts the quanta of the mode. -/
def numberOperator : Module.End ℂ D := m.creation * m.annihilation

lemma numberOperator_apply (ψ : D) : m.numberOperator ψ = m.creation (m.annihilation ψ) := rfl

/-- The expected number of quanta `⟨ψ, a† a ψ⟩` in the state `ψ` is `‖a ψ‖²`. -/
lemma inner_numberOperator (ψ : D) :
    ⟪ψ, m.numberOperator ψ⟫_ℂ = (‖m.annihilation ψ‖ : ℂ) ^ 2 := by
  rw [numberOperator_apply, ← m.inner_annihilation_left]
  exact inner_self_eq_norm_sq_to_K _

/-!

## C. The vacuum

-/

/-- A vacuum of the mode is a normalised state annihilated by the annihilation operator. -/
structure IsVacuum (Ω : D) : Prop where
  /-- The vacuum contains no quanta to annihilate, `a Ω = 0`. -/
  annihilation_eq_zero : m.annihilation Ω = 0
  /-- The vacuum is normalised. -/
  norm_eq_one : ‖Ω‖ = 1

/-- The one-quantum state `a† Ω`, obtained from a vacuum `Ω`, is normalised. -/
lemma IsVacuum.norm_creation_eq_one {m : BosonicMode D} {Ω : D} (h : m.IsVacuum Ω) :
    ‖m.creation Ω‖ = 1 := by
  rw [← h.norm_eq_one, norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ) Ω,
    m.inner_creation_left, annihilation_creation_apply, h.annihilation_eq_zero, map_zero,
    zero_add]

end BosonicMode

end QuantumMechanics
