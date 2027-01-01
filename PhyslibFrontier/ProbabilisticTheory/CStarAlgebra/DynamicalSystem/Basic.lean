/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.CStarAlgebra.Spectrum
public import Mathlib.Analysis.Calculus.FDeriv.Comp
public import Mathlib.Algebra.Star.StarAlgHom

/-!
# C⋆-dynamical systems

## i. Overview

In the algebraic approach to quantum physics, the observables of a system are the self-adjoint
elements of a C⋆-algebra `𝒜`. The dynamics is given in the Heisenberg picture. An operator `A`
evolves in time `t` to the operator `τ t A`. Each `τ t` is a ⋆-automorphism of the algebra, so it
respects sums, products and adjoints. Evolving for a time `t` and then for a time `s` is evolving
for `s + t`. Every operator moves continuously in time. A C⋆-algebra together with such a time
evolution is a C⋆-dynamical system.

The time evolution can be run backwards. Its time reversal `t ↦ τ (-t)` is again a time evolution
of the same algebra.

A ⋆-isomorphism between two C⋆-algebras carries a time evolution of one algebra to a time evolution
of the other, for example when a change of basis identifies the operators of two descriptions of a
system.

## ii. Key results

* `CStarDynamicalSystem` is a time evolution of the operators of a C⋆-algebra.
* `CStarDynamicalSystem.apply_neg_apply` says that evolving back in time undoes evolution.
* `CStarDynamicalSystem.evolution_symm` writes the inverse of the evolution as evolution back
  in time.
* `CStarDynamicalSystem.timeReversal` is the time evolution run backwards.
* `CStarDynamicalSystem.transport` carries a time evolution along a ⋆-isomorphism of the algebras.

## iii. Table of contents

- A. C⋆-dynamical systems
- B. Evolution back in time
- C. Time reversal
- D. Change of description

## iv. References

* L. Birke and J. Fröhlich, KMS, etc., C⋆-dynamical systems,
  [§2.2, equation (2.5)](https://arxiv.org/html/math-ph/0204023v1#S2.E5).
  [ref: birke_frohlich_kms]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [Chapter 2, Definition 2.7.1](https://doi.org/10.1007/978-3-662-02520-8_2).
  [ref: bratteli_robinson_1]
-/

@[expose] public section

/-! ## A. C⋆-dynamical systems -/

/-- A C⋆-dynamical system on a C⋆-algebra of operators. It is a time evolution of the operators
in the Heisenberg picture. At each time the evolution is a ⋆-automorphism of the algebra. The
evolutions satisfy the group law, and each operator moves continuously in time. -/
structure CStarDynamicalSystem (𝒜 : Type*) [CStarAlgebra 𝒜] where
  /-- The evolution of the operators over a time. -/
  evolution : ℝ → 𝒜 ≃⋆ₐ[ℂ] 𝒜
  /-- Evolving for zero time changes nothing. -/
  evolution_zero' (A : 𝒜) : evolution 0 A = A
  /-- Evolving for the time `t` and then for `s` is evolving for `s + t`. -/
  evolution_add' (s t : ℝ) (A : 𝒜) : evolution (s + t) A = evolution s (evolution t A)
  /-- Each operator moves continuously in time. -/
  continuous_evolution' (A : 𝒜) : Continuous fun t => evolution t A

namespace CStarDynamicalSystem

variable {𝒜 : Type*} [CStarAlgebra 𝒜] (τ : CStarDynamicalSystem 𝒜)

instance : CoeFun (CStarDynamicalSystem 𝒜) (fun _ => ℝ → 𝒜 ≃⋆ₐ[ℂ] 𝒜) where
  coe τ := τ.evolution

/-- Two time evolutions agree if they evolve every operator in the same way. -/
@[ext] lemma ext {τ σ : CStarDynamicalSystem 𝒜} (h : ∀ t A, τ t A = σ t A) : τ = σ := by
  obtain ⟨τ, _, _, _⟩ := τ
  obtain ⟨σ, _, _, _⟩ := σ
  congr
  funext t
  ext A
  exact h t A

/-- An operator does not change under evolution for zero time. -/
@[simp] lemma apply_zero (A : 𝒜) : τ 0 A = A := τ.evolution_zero' A

/-- Evolving for the time `s + t` is evolving for `t` and then for `s`. -/
lemma apply_add (s t : ℝ) (A : 𝒜) : τ (s + t) A = τ s (τ t A) := τ.evolution_add' s t A

/-- Each operator moves continuously in time. -/
@[fun_prop] lemma continuous_apply (A : 𝒜) : Continuous fun t => τ t A :=
  τ.continuous_evolution' A

/-- Evolution for a real time does not change the norm of an operator. -/
@[simp] lemma norm_apply (t : ℝ) (A : 𝒜) : ‖τ t A‖ = ‖A‖ := StarAlgEquiv.norm_map _ _

/-- Evolving an analytic family `f` of operators of complex time for a fixed real time `t` keeps it
analytic. -/
lemma differentiable_apply_comp {f : ℂ → 𝒜} (hf : Differentiable ℂ f) (t : ℝ) :
    Differentiable ℂ fun z => τ t (f z) :=
  (ContinuousLinearMap.mk (τ t).toAlgEquiv.toLinearMap
    (StarAlgEquiv.isometry (τ t)).continuous).differentiable.comp hf

/-- Evolution for zero time is the identity automorphism. -/
lemma evolution_zero : τ 0 = StarAlgEquiv.refl ℂ 𝒜 := by
  ext A
  exact τ.apply_zero A

/-- Evolutions for two times commute with each other. -/
lemma apply_comm (s t : ℝ) (A : 𝒜) : τ s (τ t A) = τ t (τ s A) := by
  rw [← apply_add, add_comm, apply_add]

/-! ## B. Evolution back in time -/

/-- Evolving back for the time `t` undoes evolution for the time `t`. -/
@[simp] lemma apply_neg_apply (t : ℝ) (A : 𝒜) : τ (-t) (τ t A) = A := by
  rw [← apply_add, neg_add_cancel, apply_zero]

/-- Evolving for the time `t` undoes evolution back for the time `t`. -/
@[simp] lemma apply_apply_neg (t : ℝ) (A : 𝒜) : τ t (τ (-t) A) = A := by
  simpa using τ.apply_neg_apply (-t) A

/-- The inverse of evolution for the time `t` is evolution back for the time `t`. -/
lemma evolution_symm (t : ℝ) : (τ t).symm = τ (-t) := by
  ext A
  rw [StarAlgEquiv.symm_apply_eq, apply_apply_neg]

/-! ## C. Time reversal -/

/-- The time reversal of a C⋆-dynamical system, which evolves an operator over the time `t` as
the original system does over the time `-t`. -/
def timeReversal : CStarDynamicalSystem 𝒜 where
  evolution t := τ (-t)
  evolution_zero' A := by simp
  evolution_add' s t A := by rw [neg_add, apply_add]
  continuous_evolution' A := (τ.continuous_apply A).comp continuous_neg

/-- The time-reversed system evolves an operator over the time `t` as the original system does
over the time `-t`. -/
@[simp] lemma timeReversal_apply (t : ℝ) (A : 𝒜) : τ.timeReversal t A = τ (-t) A := rfl

/-- Reversing time twice gives back the original system. -/
@[simp] lemma timeReversal_timeReversal : τ.timeReversal.timeReversal = τ := by
  ext t A
  simp

/-! ## D. Change of description -/

variable {ℬ : Type*} [CStarAlgebra ℬ] (E : 𝒜 ≃⋆ₐ[ℂ] ℬ)

/-- The time evolution of the operators `ℬ` obtained from a time evolution `τ` of the operators `𝒜`
by identifying the two algebras through the ⋆-isomorphism `E`. An operator of `ℬ` is taken to `𝒜`,
evolved there, and taken back. -/
def transport : CStarDynamicalSystem ℬ where
  evolution t := E.symm.trans ((τ t).trans E)
  evolution_zero' B := by simp
  evolution_add' s t B := by simp [apply_add]
  continuous_evolution' B :=
    (StarAlgEquiv.isometry E).continuous.comp (τ.continuous_apply (E.symm B))

/-- The transported time evolution evolves an operator of `ℬ` by evolving the corresponding
operator of `𝒜`. -/
@[simp] lemma transport_apply (t : ℝ) (B : ℬ) : τ.transport E t B = E (τ t (E.symm B)) := rfl

/-- Taking an operator of `𝒜` to `ℬ` and evolving it there is evolving it in `𝒜` and then taking it
to `ℬ`. -/
lemma transport_apply_map (t : ℝ) (A : 𝒜) : τ.transport E t (E A) = E (τ t A) := by
  simp

end CStarDynamicalSystem
