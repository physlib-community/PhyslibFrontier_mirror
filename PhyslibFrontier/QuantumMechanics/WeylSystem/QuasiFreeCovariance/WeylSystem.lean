/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.QuasiFreeCovariance.WeylIsometry
/-!

# The Weyl system of a quasi-free covariance

## i. Overview

Every covariance obeying the uncertainty relation is the covariance of a quasi-free state. This
holds for every phase space, including the infinite-dimensional one of a quantum field.

The Weyl operators of the Hilbert space of the covariance, which permute the displaced states
`W(x) Ω` up to phases, form a Weyl system. Its vacuum is the state `Ω`. This is the
Gelfand–Naimark–Segal construction of the state.

## ii. Key results

- `WeylSystem.QuasiFreeCovariance.weylSystem` : the Weyl system of a covariance.
- `WeylSystem.QuasiFreeCovariance.isQuasiFree_vacuum` : the vacuum of this Weyl system is
  quasi-free with the given covariance.
- `WeylSystem.QuasiFreeCovariance.denseRange_linearCombination_vacuum` : the vacuum is cyclic.

## iii. Table of contents

- A. The Weyl system
- B. The vacuum

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]
* Wikipedia contributors, Gelfand–Naimark–Segal construction, section The GNS construction.
  <https://en.wikipedia.org/wiki/Gelfand%E2%80%93Naimark%E2%80%93Segal_construction#The_GNS_construction>.
  [ref: wikipedia_gns_construction]

-/

@[expose] public noncomputable section

namespace QuantumMechanics

namespace WeylSystem

open Complex Matrix
open scoped ComplexConjugate ComplexOrder InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

namespace QuasiFreeCovariance

variable {ω : LinearMap.BilinForm ℝ V} (η : QuasiFreeCovariance ω)

/-!

## A. The Weyl system

-/

/-- The Weyl system of the quasi-free state with covariance `η`. -/
def weylSystem : WeylSystem ω (η.QuantumHilbertSpace →L[ℂ] η.QuantumHilbertSpace) where
  toFun x := (η.weylIsometry x).toContinuousLinearMap
  apply_zero' := η.weylIsometry_zero
  star_apply' := η.star_weylIsometry
  apply_mul_apply' := η.weylIsometry_mul_weylIsometry

lemma weylSystem_apply (x : V) (ψ : η.QuantumHilbertSpace) :
    η.weylSystem x ψ = η.weylIsometry x ψ :=
  rfl

/-!

## B. The vacuum

-/

/-- The vacuum of the Weyl system of the covariance `η`. -/
def vacuum : η.QuantumHilbertSpace := η.displacedVacuum 0

lemma weylSystem_apply_vacuum (y : V) : η.weylSystem y η.vacuum = η.displacedVacuum y := by
  simp [weylSystem_apply, vacuum, weylIsometry_displacedVacuum]

/-- The vacuum of the Weyl system built from a covariance `η` is quasi-free with covariance
`η`. -/
lemma isQuasiFree_vacuum : η.weylSystem.IsQuasiFree η.toBilinForm η.vacuum := fun y => by
  rw [weylSystem_apply_vacuum, vacuum, inner_displacedVacuum, overlap]
  simp [neg_div]

/-- The vacuum of the Weyl system of a quasi-free covariance is cyclic. -/
lemma denseRange_linearCombination_vacuum :
    DenseRange (Finsupp.linearCombination ℂ fun y => η.weylSystem y η.vacuum) := by
  simp only [weylSystem_apply_vacuum]
  exact η.denseRange_linearCombination_displacedVacuum

/-- The Weyl system of a quasi-free covariance is regular. -/
lemma isRegular_weylSystem : η.weylSystem.IsRegular :=
  η.isQuasiFree_vacuum.isRegular η.isAlt η.denseRange_linearCombination_vacuum

end QuasiFreeCovariance

end WeylSystem

end QuantumMechanics
