/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.GroupTheory.GroupAction.Defs
/-!

# The unbroken subgroup

## i. Overview

Let a symmetry group `G` act linearly on a real vector space `E` of configurations. The group
element `g` acts by the linear map `ρ g`. Fix a configuration `φ₀`, typically the minimum of a
potential. The unbroken subgroup `H` consists of the symmetries that leave `φ₀` unchanged,
`ρ g φ₀ = φ₀`. It is also called the stabiliser of `φ₀`. The other symmetries are spontaneously
broken by `φ₀`.

When the action is continuous, `H` is a closed subgroup of `G`. By the closed subgroup theorem, a
closed subgroup of a finite-dimensional Lie group is itself a Lie group. So `H` has a dimension.
That dimension is found in `UnbrokenSubgroup/LieAlgebra.lean`.

## ii. Key results

- `ClassicalMechanics.unbrokenSubgroup` : the symmetries `g` with `ρ g φ₀ = φ₀`.
- `ClassicalMechanics.isClosed_unbrokenSubgroup` : the unbroken subgroup is closed.

## iii. Table of contents

- A. The unbroken subgroup

## iv. References

* J. Goldstone, A. Salam and S. Weinberg, Broken Symmetries, Phys. Rev. 127 (1962), 965–970,
  abstract and Section II (continuous symmetries of a theory and the subgroup leaving the ground
  state invariant). <https://doi.org/10.1103/PhysRev.127.965>. [ref: goldstone_salam_weinberg_1962]
* C. P. Burgess, Goldstone and Pseudo-Goldstone Bosons in Nuclear, Particle and Condensed-Matter
  Physics, Section 1.5.2 (the subgroup of symmetries that leave the ground state unchanged).
  <https://ar5iv.labs.arxiv.org/html/hep-th/9808176#Ch1.S5.SS2>. [ref: burgess_goldstone_2000]

-/

@[expose] public section

namespace ClassicalMechanics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [Group G]

/-!

## A. The unbroken subgroup

-/

/-- The unbroken subgroup at the configuration `φ₀` consists of the symmetries `g` that leave `φ₀`
unchanged, `ρ g φ₀ = φ₀`, where `ρ g` is the action of `g` on the configurations. It is the
stabiliser of `φ₀` for this action, `MulAction.stabilizer` in Mathlib. -/
def unbrokenSubgroup (ρ : G →* E →L[ℝ] E) (φ₀ : E) : Subgroup G :=
  letI : MulAction G E := MulAction.compHom E ρ
  MulAction.stabilizer G φ₀

variable {ρ : G →* E →L[ℝ] E} {φ₀ : E}

@[simp]
lemma mem_unbrokenSubgroup {g : G} : g ∈ unbrokenSubgroup ρ φ₀ ↔ ρ g φ₀ = φ₀ :=
  Iff.rfl

/-- The unbroken subgroup of a continuous linear action is closed. -/
lemma isClosed_unbrokenSubgroup [TopologicalSpace G] (hρ : Continuous ρ) :
    IsClosed (unbrokenSubgroup ρ φ₀ : Set G) :=
  isClosed_eq ((ContinuousLinearMap.apply ℝ E φ₀).continuous.comp hρ) continuous_const

end ClassicalMechanics
