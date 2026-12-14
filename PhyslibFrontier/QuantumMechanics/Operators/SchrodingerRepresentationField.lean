/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.Operators.Position
public import Physlib.QuantumMechanics.Operators.Momentum
/-!

# The field operators `q·Q + p·P` of the Schrödinger representation

## i. Overview

A particle in `n` dimensions has position operators `Q_j` and momentum operators `P_j`. Pairing
them with a phase-space vector `x = (q, p) ∈ ℝ²ⁿ` gives the field operator
`A_S(q, p) = q·Q + p·P`. The canonical commutation relations `[Q_j, P_k] = i δ_jk` then take the
form `[A_S(x), A_S(y)] = iΠ(x, y)`, with `Π` the standard symplectic form of
`Space.symplecticForm`; this is not yet proved here.

In the Schrödinger representation the Hilbert space is `L²(ℝⁿ)`, here `SpaceDHilbertSpace n`. The
operator `Q_j` multiplies a wavefunction by `r_j`, and `P_j = -i∂_j`. These operators are unbounded,
so they act on a common dense subspace that they map into itself: the Schwartz functions.

We use units with `ℏ = 1`, as is usual for the canonical commutation relations, so `P_j` is
Physlib's momentum operator `𝐩 j` divided by `ℏ`. The phase space `ℝ²ⁿ` is `Space n × Space n`.

## ii. Key results

- `schrodingerRepresentationFieldCLM` : `A_S(q, p) = q·Q + p·P` acting on Schwartz functions.
- `schrodingerRepresentationFieldCLM_apply` :
  `(A_S(q, p) ψ)(r) = Σ_j (q_j r_j ψ(r) - i p_j ∂_j ψ(r))`.
- `schrodingerRepresentationFieldOperator` : `A_S(q, p)` as an operator on `L²(ℝⁿ)` with the
  Schwartz functions as its domain.
- `schrodingerRepresentationFieldOperator_hasDenseDomain` : this domain is dense.

## iii. Table of contents

- A. The field operator on Schwartz functions
- B. The field operator on the Hilbert space

## iv. References

* B. C. Hall, Quantum Theory for Mathematicians, Chapters 12 and 14. [ref: hall2013quantum]

-/

@[expose] public section

namespace QuantumMechanics

noncomputable section

open Complex Constants Space MeasureTheory
open SpaceDHilbertSpace SchwartzSubmodule
open scoped SchwartzMap

/-!

## A. The field operator on Schwartz functions

-/

/-- The field operator `A_S(q, p) = q·Q + p·P` of the Schrödinger representation, acting on
Schwartz functions, where `Q_j` is multiplication by `r_j` and `P_j = -i∂_j` (units `ℏ = 1`).
The name refers to the Schrödinger representation of the canonical commutation relations, not to
the Schrödinger quantum field `ψ̂(r)` of non-relativistic many-body theory. -/
def schrodingerRepresentationFieldCLM {n : ℕ} (x : Space n × Space n) :
    𝓢(Space n, ℂ) →L[ℂ] 𝓢(Space n, ℂ) :=
  ∑ j, ((x.1 j : ℂ) • 𝐱 j + ((x.2 j : ℂ) / ℏ) • 𝐩 j)

/-- The field operator acts on a wavefunction as
`(A_S(q, p) ψ)(r) = Σ_j (q_j r_j ψ(r) - i p_j ∂_j ψ(r))`. -/
lemma schrodingerRepresentationFieldCLM_apply {n : ℕ} (x : Space n × Space n) (ψ : 𝓢(Space n, ℂ))
    (r : Space n) :
    schrodingerRepresentationFieldCLM x ψ r = ∑ j, (x.1 j * r j * ψ r - I * x.2 j * ∂[j] ψ r) := by
  simp only [schrodingerRepresentationFieldCLM, _root_.sum_apply]
  congr 1
  ext j
  simp only [_root_.add_apply, _root_.smul_apply, positionCLM_apply, momentumCLM_apply,
    smul_eq_mul]
  field_simp
  ring

/-!

## B. The field operator on the Hilbert space

-/

/-- The field operator `A_S(q, p) = q·Q + p·P` as an operator on the Hilbert space `L²(ℝⁿ)`,
defined on the dense subspace of Schwartz functions. -/
def schrodingerRepresentationFieldOperator {n : ℕ} (x : Space n × Space n) :
    SpaceDHilbertSpace n →ₗ.[ℂ] SpaceDHilbertSpace n where
  domain := SchwartzSubmodule n
  toFun := (schwartzIncl volume).1 ∘ₗ (schrodingerRepresentationFieldCLM x).1 ∘ₗ
    (schwartzEquiv volume).symm.1

lemma schrodingerRepresentationFieldOperator_domain {n : ℕ} (x : Space n × Space n) :
    (schrodingerRepresentationFieldOperator x).domain = SchwartzSubmodule n := rfl

lemma schrodingerRepresentationFieldOperator_apply {n : ℕ} (x : Space n × Space n)
    (ψ : (schrodingerRepresentationFieldOperator x).domain) :
    schrodingerRepresentationFieldOperator x ψ =
      schwartzEquiv volume
        (schrodingerRepresentationFieldCLM x ((schwartzEquiv volume).symm ψ)) := rfl

/-- The Schwartz functions, on which the field operator is defined, are dense in `L²(ℝⁿ)`. -/
lemma schrodingerRepresentationFieldOperator_hasDenseDomain {n : ℕ} (x : Space n × Space n) :
    (schrodingerRepresentationFieldOperator x).HasDenseDomain :=
  SchwartzSubmodule.dense n _

end

end QuantumMechanics
