/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.Group.Pi.Basic
/-!

# Spin configurations with a boundary condition

## i. Overview

In statistical mechanics on a lattice, the spins of a finite region `Λ` fluctuate while the spins
outside `Λ` are held fixed. The fixed spins form the boundary condition `τ`, a configuration of
the whole lattice. A configuration `σ` of the region and the boundary condition together give
a configuration of the whole lattice. It has the spins of `σ` inside `Λ` and those of `τ` outside.

For nested regions `Λ ⊆ Λ'`, the configuration of the whole lattice can be built in two steps.
The spins of `Λ` are put into a configuration of `Λ'`, and the result is completed by a boundary
condition outside `Λ'`. Restricting a configuration of the whole lattice to `Λ` and completing it
by itself gives the same configuration back.

## ii. Key results

- `IsingSpin.withBoundaryCondition` : the configuration of the whole lattice made from the spins
  of a region and a boundary condition.
- `IsingSpin.withBoundaryCondition_of_subset` : building the configuration in two steps through
  a larger region gives the same configuration.
- `IsingSpin.withBoundaryCondition_restrict` : completing the spins of a configuration in a
  region by the configuration itself gives it back.

## iii. Table of contents

- A. The configuration with a boundary condition
- B. Spin flip and aligned spins
- C. Nested regions

## iv. References

* Wikipedia contributors, Gibbs measure, section "Formal definition on lattices" (the
  configuration equal to a given one inside a finite region and to the boundary condition
  outside), <https://en.wikipedia.org/wiki/Gibbs_measure#Formal_definition_on_lattices>.
  [ref: wikipedia_gibbs_measure]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingSpin

variable {V : Type*} {Λ Λ' : Finset V}

/-! ## A. The configuration with a boundary condition -/

/-- The spin configuration of the whole lattice with the spins of the configuration `σ` of the
finite region `Λ` inside `Λ`, and the spins of the boundary condition `τ` outside `Λ`. -/
noncomputable def withBoundaryCondition (σ : Λ → IsingSpin) (τ : V → IsingSpin) :
    V → IsingSpin :=
  Function.extend Subtype.val σ τ

/-- Inside the region, the configuration has the spins of the region. -/
@[simp] lemma withBoundaryCondition_apply_coe (σ : Λ → IsingSpin) (τ : V → IsingSpin) (x : Λ) :
    withBoundaryCondition σ τ x = σ x :=
  Subtype.val_injective.extend_apply σ τ x

/-- At a site `x` in the region, the configuration has the spin of the region at `x`. -/
lemma withBoundaryCondition_apply_of_mem (σ : Λ → IsingSpin) (τ : V → IsingSpin) {x : V}
    (hx : x ∈ Λ) : withBoundaryCondition σ τ x = σ ⟨x, hx⟩ :=
  withBoundaryCondition_apply_coe σ τ ⟨x, hx⟩

/-- At a site `x` outside the region, the configuration has the spin of the boundary condition
at `x`. -/
lemma withBoundaryCondition_apply_of_notMem (σ : Λ → IsingSpin) (τ : V → IsingSpin) {x : V}
    (hx : x ∉ Λ) : withBoundaryCondition σ τ x = τ x :=
  Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hx (ha ▸ a.2)

/-! ## B. Spin flip and aligned spins -/

/-- Flipping the spins of the region and of the boundary condition flips every spin of the
configuration. -/
@[simp] lemma withBoundaryCondition_neg (σ : Λ → IsingSpin) (τ : V → IsingSpin) :
    withBoundaryCondition (-σ) (-τ) = -withBoundaryCondition σ τ :=
  Function.extend_neg _ _ _

/-- When every spin of the region and of the boundary condition is equal to `s`, every spin of
the configuration is equal to `s`. -/
@[simp] lemma withBoundaryCondition_const (s : IsingSpin) :
    withBoundaryCondition (fun _ : Λ => s) (fun _ : V => s) = fun _ => s :=
  Function.extend_const _ s

/-! ## C. Nested regions -/

/-- For nested regions `Λ ⊆ Λ'`, put the spins `ρ` of `Λ` into the configuration of `Λ'` given by
the spins `σ` and the boundary condition `τ`. Completing the result by `τ` outside `Λ'` gives the
same configuration of the whole lattice. -/
lemma withBoundaryCondition_of_subset (h : Λ ⊆ Λ') (ρ : Λ → IsingSpin) (σ : Λ' → IsingSpin)
    (τ : V → IsingSpin) :
    withBoundaryCondition (fun x : Λ' => withBoundaryCondition ρ (withBoundaryCondition σ τ) x) τ =
      withBoundaryCondition ρ (withBoundaryCondition σ τ) := by
  funext y
  by_cases hy : y ∈ Λ'
  · exact withBoundaryCondition_apply_of_mem _ τ hy
  · rw [withBoundaryCondition_apply_of_notMem _ _ hy,
      withBoundaryCondition_apply_of_notMem _ _ fun hyΛ => hy (h hyΛ),
      withBoundaryCondition_apply_of_notMem _ _ hy]

/-- Completing the spins of a configuration `η` of the whole lattice in a region by `η` itself
outside the region gives `η` back. -/
@[simp] lemma withBoundaryCondition_restrict (η : V → IsingSpin) :
    withBoundaryCondition (fun x : Λ => η x) η = η := by
  funext y
  by_cases hy : y ∈ Λ
  · exact withBoundaryCondition_apply_of_mem _ η hy
  · exact withBoundaryCondition_apply_of_notMem _ η hy

/-- For nested regions `Λ ⊆ Λ'`, the configuration given by the spins `σ` of `Λ'` and the
boundary condition `τ` has, inside `Λ`, the spins of `σ`. -/
lemma withBoundaryCondition_restrict_of_subset (h : Λ ⊆ Λ') (σ : Λ' → IsingSpin)
    (τ : V → IsingSpin) :
    (fun x : Λ => withBoundaryCondition σ τ x) = fun x : Λ => σ ⟨x, h x.2⟩ :=
  funext fun x => withBoundaryCondition_apply_of_mem σ τ (h x.2)

end IsingSpin

end Physlib.CondensedMatter
