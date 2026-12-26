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

Configurations are ordered site by site, with spin down below spin up. Raising spins of the region
or of the boundary condition raises the configuration of the whole lattice.

For nested regions `Λ ⊆ Λ'`, the configuration of the whole lattice can be built in two steps.
The spins of `Λ` are put into a configuration of `Λ'`, and the result is completed by a boundary
condition outside `Λ'`. Restricting a configuration of the whole lattice to `Λ` and completing it
by itself gives the same configuration back. When the spins of a region are replaced twice, only the
last replacement counts. A configuration of `Λ'` and one of `Λ` can therefore exchange their spins
inside `Λ`, and a second exchange restores both.

The sites can be relabelled by an injective map, such as a symmetry of the lattice. This relabels
the spins of the region and those of the boundary condition in the same way.

## ii. Key results

- `IsingSpin.withBoundaryCondition` : the configuration of the whole lattice made from the spins
  of a region and a boundary condition.
- `IsingSpin.withBoundaryCondition_mono` : raising spins of the region or of the boundary condition
  raises the configuration.
- `IsingSpin.withBoundaryCondition_withBoundaryCondition` : replacing the spins of a region twice
  is the same as replacing them once by the last spins.
- `IsingSpin.withBoundaryCondition_of_subset` : building the configuration in two steps through
  a larger region gives the same configuration.
- `IsingSpin.withBoundaryCondition_restrict` : completing the spins of a configuration in a
  region by the configuration itself gives it back.
- `IsingSpin.exchangeOfSubset` : the exchange of the spins inside the smaller of two nested regions
  between a configuration of each region.
- `IsingSpin.exchangeOfSubset_involutive` : exchanging the spins twice restores both configurations.
- `IsingSpin.withBoundaryCondition_comp` : relabelling the sites relabels the spins of the region
  and those of the boundary condition.

## iii. Table of contents

- A. The configuration with a boundary condition
- B. Spin flip and aligned spins
- C. Ordered configurations
- D. Nested regions
- E. Relabelled sites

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

/-! ## C. Ordered configurations -/

/-- Raising spins of the region or of the boundary condition raises spins of the configuration. -/
lemma withBoundaryCondition_mono {σ σ' : Λ → IsingSpin} {τ τ' : V → IsingSpin} (hσ : σ ≤ σ')
    (hτ : τ ≤ τ') : withBoundaryCondition σ τ ≤ withBoundaryCondition σ' τ' := by
  intro x
  by_cases hx : x ∈ Λ
  · simpa only [withBoundaryCondition_apply_of_mem _ _ hx] using hσ ⟨x, hx⟩
  · simpa only [withBoundaryCondition_apply_of_notMem _ _ hx] using hτ x

/-- With a fixed boundary condition, the configuration with every spin of the region down is the
lowest. -/
lemma withBoundaryCondition_down_le (σ : Λ → IsingSpin) (τ : V → IsingSpin) :
    withBoundaryCondition (fun _ : Λ => down) τ ≤ withBoundaryCondition σ τ :=
  withBoundaryCondition_mono (fun x => down_le (σ x)) le_rfl

/-- With a fixed boundary condition, an increasing observable `f` is never smaller than its value
when every spin of the region is down. -/
lemma apply_withBoundaryCondition_sub_down_nonneg {f : (V → IsingSpin) → ℝ} (hf : Monotone f)
    (τ : V → IsingSpin) :
    0 ≤ fun σ : Λ → IsingSpin =>
      f (withBoundaryCondition σ τ) - f (withBoundaryCondition (fun _ : Λ => down) τ) :=
  fun σ => sub_nonneg.2 (hf (withBoundaryCondition_down_le σ τ))

/-- With a fixed boundary condition, the excess of an increasing observable `f` over its value when
every spin of the region is down increases with the spins of the region. -/
lemma apply_withBoundaryCondition_sub_down_monotone {f : (V → IsingSpin) → ℝ} (hf : Monotone f)
    (τ : V → IsingSpin) :
    Monotone fun σ : Λ → IsingSpin =>
      f (withBoundaryCondition σ τ) - f (withBoundaryCondition (fun _ : Λ => down) τ) :=
  fun _ _ h => sub_le_sub_right (hf (withBoundaryCondition_mono h le_rfl)) _

/-- Taking the smaller spin at each site of two configurations can be done separately in the
region and in the boundary condition. -/
lemma withBoundaryCondition_inf (σ σ' : Λ → IsingSpin) (τ τ' : V → IsingSpin) :
    withBoundaryCondition (σ ⊓ σ') (τ ⊓ τ') =
      withBoundaryCondition σ τ ⊓ withBoundaryCondition σ' τ' := by
  funext x
  by_cases hx : x ∈ Λ
  · simp [withBoundaryCondition_apply_of_mem _ _ hx]
  · simp [withBoundaryCondition_apply_of_notMem _ _ hx]

/-- Taking the larger spin at each site of two configurations can be done separately in the
region and in the boundary condition. -/
lemma withBoundaryCondition_sup (σ σ' : Λ → IsingSpin) (τ τ' : V → IsingSpin) :
    withBoundaryCondition (σ ⊔ σ') (τ ⊔ τ') =
      withBoundaryCondition σ τ ⊔ withBoundaryCondition σ' τ' := by
  funext x
  by_cases hx : x ∈ Λ
  · simp [withBoundaryCondition_apply_of_mem _ _ hx]
  · simp [withBoundaryCondition_apply_of_notMem _ _ hx]

/-! ## D. Nested regions -/

/-- Replacing the spins of a region twice gives the same configuration as replacing them once by
the last spins `ρ`. -/
@[simp] lemma withBoundaryCondition_withBoundaryCondition (ρ σ : Λ → IsingSpin)
    (τ : V → IsingSpin) :
    withBoundaryCondition ρ (withBoundaryCondition σ τ) = withBoundaryCondition ρ τ := by
  funext x
  by_cases hx : x ∈ Λ
  · simp only [withBoundaryCondition_apply_of_mem _ _ hx]
  · simp only [withBoundaryCondition_apply_of_notMem _ _ hx]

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

/-- For nested regions `Λ ⊆ Λ'`, putting the spins of a configuration `σ` of `Λ'` into `Λ` again
changes nothing. -/
lemma withBoundaryCondition_restrict_self_of_subset (h : Λ ⊆ Λ') (σ : Λ' → IsingSpin)
    (τ : V → IsingSpin) :
    withBoundaryCondition (fun x : Λ => σ ⟨x, h x.2⟩) (withBoundaryCondition σ τ) =
      withBoundaryCondition σ τ := by
  rw [← withBoundaryCondition_restrict_of_subset h σ τ, withBoundaryCondition_restrict]

/-- For nested regions `Λ ⊆ Λ'`, the exchange of the spins inside `Λ` between a configuration of
`Λ'` and a configuration of `Λ`. The spins of `Λ'` outside `Λ` stay as they are. The boundary
condition `τ` only completes the configuration of `Λ'` to the whole lattice, and the result does
not depend on it. -/
noncomputable def exchangeOfSubset (h : Λ ⊆ Λ') (τ : V → IsingSpin)
    (p : (Λ' → IsingSpin) × (Λ → IsingSpin)) : (Λ' → IsingSpin) × (Λ → IsingSpin) :=
  (fun x => withBoundaryCondition p.2 (withBoundaryCondition p.1 τ) x, fun x => p.1 ⟨x, h x.2⟩)

/-- For nested regions `Λ ⊆ Λ'`, exchanging the spins inside `Λ` puts the spins `ρ` of `Λ` into the
configuration `σ` of `Λ'`, and leaves the spins of `σ` as the configuration of `Λ`. -/
lemma exchangeOfSubset_mk (h : Λ ⊆ Λ') (τ : V → IsingSpin) (σ : Λ' → IsingSpin)
    (ρ : Λ → IsingSpin) :
    exchangeOfSubset h τ (σ, ρ) =
      (fun x : Λ' => withBoundaryCondition ρ (withBoundaryCondition σ τ) x,
        fun x : Λ => σ ⟨x, h x.2⟩) := rfl

/-- For nested regions, exchanging the spins inside the smaller region twice gives both
configurations back. -/
lemma exchangeOfSubset_involutive (h : Λ ⊆ Λ') (τ : V → IsingSpin) :
    Function.Involutive (exchangeOfSubset h τ) := by
  rintro ⟨σ, ρ⟩
  simp only [exchangeOfSubset_mk, withBoundaryCondition_of_subset h,
    withBoundaryCondition_withBoundaryCondition, withBoundaryCondition_restrict_self_of_subset h,
    withBoundaryCondition_apply_coe]

/-! ## E. Relabelled sites -/

/-- Take the configuration with the spins `σ` on the image of a region `Λ` under an injective map
`φ` of the sites, and with the boundary condition `τ`. Composing it with `φ` pulls the spins `σ`
back to `Λ` and gives the boundary condition `τ ∘ φ`. -/
lemma withBoundaryCondition_comp {W : Type*} [DecidableEq V] {φ : W → V}
    (hφ : Function.Injective φ) (Λ : Finset W) (σ : Λ.image φ → IsingSpin) (τ : V → IsingSpin) :
    withBoundaryCondition σ τ ∘ φ =
      withBoundaryCondition (fun x : Λ => σ ⟨φ x, Finset.mem_image_of_mem φ x.2⟩) (τ ∘ φ) := by
  funext x
  by_cases hx : x ∈ Λ
  · rw [Function.comp_apply, withBoundaryCondition_apply_of_mem σ τ (Finset.mem_image_of_mem φ hx),
      withBoundaryCondition_apply_of_mem _ _ hx]
  · rw [Function.comp_apply,
      withBoundaryCondition_apply_of_notMem σ τ (hφ.mem_finset_image.not.2 hx),
      withBoundaryCondition_apply_of_notMem _ _ hx, Function.comp_apply]

end IsingSpin

end Physlib.CondensedMatter
