/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRRepresentation.SchrodingerRepresentation
/-!

# Smooth vectors of the Schrödinger representation

## i. Overview

In the Schrödinger representation of the Weyl relations the Hilbert space is `L²(ℝⁿ)`. The Weyl
operators are `(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)`. A state `ψ` is a smooth vector if
`W_S(x) ψ` is a smooth function of the phase-space vector `x = (q, p)`.

Every Schwartz function is a smooth vector. The generator of `t ↦ W_S(t x)` acts on the Schwartz
functions as the field operator `A_S(x) = q·Q + p·P`, and `A_S(x)` maps them into themselves. So
`W_S(x) f` can be differentiated any number of times for a Schwartz function `f`.

## ii. Key results

- `WeylSystem.schwartzSubmodule_le_smoothVectors_schrodingerRepresentation` : the Schwartz functions
  are smooth vectors of the Schrödinger representation.
- `WeylSystem.contDiff_schrodingerRepresentation_apply_schwartzEquiv` : `W_S(x) f` is smooth in the
  phase-space vector `x` for every Schwartz function `f`.

## iii. Table of contents

- A. The Schwartz functions are smooth vectors

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open MeasureTheory SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

/-!

## A. The Schwartz functions are smooth vectors

-/

/-- The Schwartz functions are smooth vectors of the Schrödinger representation of the Weyl
relations. -/
lemma schwartzSubmodule_le_smoothVectors_schrodingerRepresentation (n : ℕ) :
    SchwartzSubmodule n ≤ (schrodingerRepresentation n).smoothVectors :=
  CCRRepresentation.domain_le_smoothVectors _ (Space.symplecticForm_isAlt n)
    (schrodingerRepresentation_isRegular n) (A := CCRRepresentation.schrodingerRepresentation n)
    schrodingerRepresentationFieldOperator_le_generator

/-- For every Schwartz function `f`, the state `W_S(x) f` is a smooth function of the phase-space
vector `x`. -/
lemma contDiff_schrodingerRepresentation_apply_schwartzEquiv {n : ℕ} (f : 𝓢(Space n, ℂ)) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun x => schrodingerRepresentation n x (schwartzEquiv volume f : SpaceDHilbertSpace n) :=
  ((schrodingerRepresentation n).mem_smoothVectors_iff).1
    (schwartzSubmodule_le_smoothVectors_schrodingerRepresentation n (schwartzEquiv volume f).2)

end WeylSystem

end QuantumMechanics
