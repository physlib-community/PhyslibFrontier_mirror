/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
/-!

# Common eigenvectors of commuting endomorphisms

## i. Overview

A family of pairwise commuting endomorphisms of a finite-dimensional vector space over an
algebraically closed field has a common eigenvector. More precisely, every nonzero subspace
preserved by all of them contains one.

## ii. Key results

- `Module.End.exists_mem_ne_zero_forall_exists_apply_eq_smul_of_commute` : a nonzero subspace
  preserved by a commuting family contains a common eigenvector of the family.

## iii. Table of contents

- A. Common eigenvectors

## iv. References

* Wikipedia, Commuting matrices, section Characterizations and properties.
  <https://en.wikipedia.org/wiki/Commuting_matrices#Characterizations_and_properties>.
  [ref: wikipedia_commuting_matrices]

-/

@[expose] public section

namespace Module.End

variable {K V ι : Type*} [Field K] [IsAlgClosed K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-!

## A. Common eigenvectors

-/

/-- A nonzero subspace preserved by a family of pairwise commuting endomorphisms of a
finite-dimensional vector space over an algebraically closed field contains a common
eigenvector of the family. -/
lemma exists_mem_ne_zero_forall_exists_apply_eq_smul_of_commute (f : ι → End K V)
    (hf : ∀ i j, Commute (f i) (f j)) (W : Submodule K V) (hW : ∀ i, ∀ x ∈ W, f i x ∈ W)
    (hW0 : W ≠ ⊥) : ∃ x ∈ W, x ≠ 0 ∧ ∀ i, ∃ a : K, f i x = a • x := by
  induction hn : Module.finrank K W using Nat.strong_induction_on generalizing W with
  | _ n ih =>
  by_cases hs : ∀ i, ∃ a : K, ∀ x ∈ W, f i x = a • x
  · obtain ⟨x, hxW, hx0⟩ := W.exists_mem_ne_zero_of_ne_bot hW0
    exact ⟨x, hxW, hx0, fun i => (hs i).imp fun a ha => ha x hxW⟩
  · push Not at hs
    obtain ⟨i, hi⟩ := hs
    have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW0
    obtain ⟨a, ha⟩ := exists_eigenvalue ((f i).restrict (hW i))
    obtain ⟨⟨y, hyW⟩, hy, hy0⟩ := ha.exists_hasEigenvector
    rw [mem_eigenspace_iff, Subtype.ext_iff, LinearMap.restrict_apply, Submodule.coe_smul] at hy
    have hW' : ∀ j, ∀ x ∈ W ⊓ (f i).eigenspace a, f j x ∈ W ⊓ (f i).eigenspace a := by
      rintro j x ⟨hxW, hx⟩
      refine ⟨hW j x hxW, ?_⟩
      rw [SetLike.mem_coe, mem_eigenspace_iff] at hx ⊢
      rw [← mul_apply_eq_comp, (hf i j).eq, mul_apply_eq_comp, hx, map_smul]
    have hW'0 : W ⊓ (f i).eigenspace a ≠ ⊥ := by
      refine (Submodule.ne_bot_iff _).2 ⟨y, ⟨hyW, ?_⟩, fun h => hy0 (Subtype.ext h)⟩
      rw [SetLike.mem_coe, mem_eigenspace_iff]
      exact hy
    have hlt : W ⊓ (f i).eigenspace a < W := by
      refine lt_of_le_of_ne inf_le_left fun h => ?_
      obtain ⟨x, hxW, hx⟩ := hi a
      have hx' : x ∈ W ⊓ (f i).eigenspace a := by rw [h]; exact hxW
      exact hx (mem_eigenspace_iff.1 hx'.2)
    obtain ⟨x, hx, hx0, h⟩ := ih _ (hn ▸ Submodule.finrank_lt_finrank_of_lt hlt) _ hW' hW'0 rfl
    exact ⟨x, hx.1, hx0, h⟩

end Module.End
