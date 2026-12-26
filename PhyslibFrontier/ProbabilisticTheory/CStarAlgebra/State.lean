/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearMap
public import Physlib.ProbabilisticTheory.CStarAlgebra.State

/-!
# Mixtures and correlations of states of a C⋆-algebra

## i. Overview

A mixture of two states prepares the first state with probability `t` and the second with
probability `1 - t`. Its expectation value of an observable is the same mixture of the two
expectation values. Every operator is a combination of two observables, its real and imaginary
parts. So the expectation value of every operator in the mixture is again the mixture of the two
expectation values.

The expectation value of a state is a continuous linear function of the operator. So the
correlation `z ↦ ω(A f(z))` of an operator `A` with an analytic family `f` of operators of complex
time is again analytic.

## ii. Key results

* `ProbabilisticTheory.State.mix_apply` gives the expectation value of an observable in a mixture
  of two states.
* `ProbabilisticTheory.State.extend_mix` gives the expectation value of an operator in a mixture
  of two states.
* `ProbabilisticTheory.State.differentiable_extend_mul` says that correlations with an analytic
  family of operators are analytic.

## iii. Table of contents

- A. Mixtures of states
- B. Correlations with analytic families of operators

## iv. References

* None.
-/

@[expose] public section

namespace ProbabilisticTheory.State

open ComplexOrder

variable {𝒜 : Type*} [CStarAlgebra 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜]

/-! ## A. Mixtures of states -/

/-- The expectation value of an observable `A` in the mixture of the states `ω₁` and `ω₂`, with
probability `t` for `ω₁`, is the mixture `t ω₁(A) + (1 - t) ω₂(A)` of the two expectation
values. -/
lemma mix_apply {P : ProbabilisticTheory} (ω₁ ω₂ : P.State) (t : unitInterval)
    (A : P.Observables) :
    Channel.mix ω₁ ω₂ t A = (t : ℝ) * ω₁ A + (1 - (t : ℝ)) * ω₂ A :=
  Channel.mix_apply ω₁ ω₂ t A

/-- The expectation value of an operator `A` in the mixture of the states `ω₁` and `ω₂`, with
probability `t` for `ω₁`, is the mixture `t ω₁(A) + (1 - t) ω₂(A)` of the two expectation
values. -/
lemma extend_mix (ω₁ ω₂ : (ofCStarAlgebra 𝒜).State) (t : unitInterval) (A : 𝒜) :
    extend (Channel.mix ω₁ ω₂ t) A = (t : ℂ) * ω₁.extend A + (1 - (t : ℂ)) * ω₂.extend A := by
  rw [← realPart_add_I_smul_imaginaryPart A]
  simp only [map_add, map_smul, extend_apply, smul_eq_mul]
  rw [mix_apply, mix_apply]
  push_cast
  ring

/-! ## B. Correlations with analytic families of operators -/

/-- Let `f` be an analytic family of operators of complex time. Then for any operator `A` the
correlation `z ↦ ω(A f(z))` in the state `ω` is analytic at every complex time. -/
lemma differentiable_extend_mul (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) {f : ℂ → 𝒜}
    (hf : Differentiable ℂ f) : Differentiable ℂ fun z => ω.extend (A * f z) :=
  (ContinuousLinearMap.mk ω.extend.toLinearMap (map_continuous ω.extend)).differentiable.comp
    ((differentiable_const A).mul hf)

end ProbabilisticTheory.State
