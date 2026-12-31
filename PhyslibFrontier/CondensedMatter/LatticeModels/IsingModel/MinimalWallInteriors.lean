/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.BoundaryBonds
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.WithBoundaryCondition
/-!

# Minimal domain walls around a spin

## i. Overview

With plus boundary conditions the down spins form a finite set. Its boundary separates
any chosen down spin from the exterior, but may include unrelated droplets and holes.
We retain only a minimal separating set of bonds from that boundary. Minimality here
means inclusion, not shortest perimeter. The resulting family of possible interiors
is independent of the spin configuration.

## ii. Key results

- `IsingModel.minimalWallInteriors` : candidate interiors for the Peierls argument.
- `IsingModel.exists_mem_minimalWallInteriors_of_down` : cover of the down-spin event.

## iii. Table of contents

- A. Minimal separating boundaries
- B. Domain walls with plus boundary spins

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin

variable {V : Type*} [DecidableEq V] (I : IsingModel V) (Λ : Finset V) (x : V)

/-! ## A. Minimal separating boundaries -/

/-- Subsets of the volume `Λ` containing the site `x` whose boundary bonds are minimal
under inclusion among all such subsets' boundaries. -/
noncomputable def minimalWallInteriors : Finset (Finset V) := by
  classical
  exact Λ.powerset.filter fun A => x ∈ A ∧ ∀ B ⊆ Λ, x ∈ B →
    I.boundaryBonds B ⊆ I.boundaryBonds A → I.boundaryBonds A ⊆ I.boundaryBonds B

variable {I Λ x} {A : Finset V}

lemma mem_minimalWallInteriors : A ∈ I.minimalWallInteriors Λ x ↔
    A ⊆ Λ ∧ x ∈ A ∧ ∀ B ⊆ Λ, x ∈ B →
      I.boundaryBonds B ⊆ I.boundaryBonds A → I.boundaryBonds A ⊆ I.boundaryBonds B := by
  simp only [minimalWallInteriors, Finset.mem_filter, Finset.mem_powerset]

/-- Every boundary around a site contains a minimal boundary around that site. -/
lemma exists_mem_minimalWallInteriors (I : IsingModel V) (hA : A ⊆ Λ) (hx : x ∈ A) :
    ∃ B ∈ I.minimalWallInteriors Λ x, I.boundaryBonds B ⊆ I.boundaryBonds A := by
  let F := Λ.powerset.filter fun B => x ∈ B ∧ I.boundaryBonds B ⊆ I.boundaryBonds A
  have ha : A ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hA, hx, le_rfl⟩
  obtain ⟨B, hb, hmin⟩ := F.exists_min_image (fun B => (I.boundaryBonds B).card) ⟨A, ha⟩
  obtain ⟨hB, hxb, hba⟩ := Finset.mem_filter.mp hb
  refine ⟨B, mem_minimalWallInteriors.mpr ⟨Finset.mem_powerset.mp hB, hxb, ?_⟩, hba⟩
  intro C hC hxc hcb
  exact (Finset.eq_of_subset_of_card_le hcb (hmin C (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr hC, hxc, hcb.trans hba⟩))).symm.subset

/-! ## B. Domain walls with plus boundary spins -/

/-- With plus boundary spins every down spin lies inside a minimal wall of broken bonds. -/
lemma exists_mem_minimalWallInteriors_of_down (I : IsingModel V) {σ : Λ → IsingSpin}
    (h : withBoundaryCondition σ (fun _ => up) x = down) :
    ∃ A ∈ I.minimalWallInteriors Λ x,
      I.boundaryBonds A ⊆ I.brokenBonds Λ (withBoundaryCondition σ (fun _ => up)) := by
  have hx : x ∈ Λ := by
    by_contra hn
    simp [withBoundaryCondition_apply_of_notMem _ _ hn] at h
  rw [brokenBonds_withBoundaryCondition_up]
  exact I.exists_mem_minimalWallInteriors (Finset.filter_subset _ _) (Finset.mem_filter.mpr ⟨hx, h⟩)

end Physlib.CondensedMatter.IsingModel
