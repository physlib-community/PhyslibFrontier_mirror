/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.MinimalWallInteriors
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.SquareLattice.BoundaryBonds
/-!

# Minimal domain walls on the square lattice

## i. Overview

The Peierls argument sums over the minimal walls around a site. Counting them needs each wall to
be in one piece. A part of a wall which is closed under sharing plaquettes is itself a wall. A
minimal wall therefore cannot split into pieces with no common plaquette, so its bonds are
connected through plaquettes.

## ii. Key results

- `IsingModel.preconnected_boundaryBonds_of_mem_minimalWallInteriors` : minimal walls are
  connected.

## iii. Table of contents

- A. Connectedness of minimal walls

## iv. References

* Wikipedia contributors, Ising model, section "Peierls droplets" (droplets of reversed spins,
  whose energy grows with their perimeter, are rare at low temperature),
  <https://en.wikipedia.org/wiki/Ising_model#Peierls_droplets>. [ref: wikipedia_ising_model]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open Crystal

variable {J : ℝ} {L : ℕ} {A : Finset (bravais 2).Site} {x : (bravais 2).Site}

/-! ## A. Connectedness of minimal walls -/

/-- The bonds of a minimal wall around a site in a box are connected through shared
plaquettes. -/
lemma preconnected_boundaryBonds_of_mem_minimalWallInteriors
    (hA : A ∈ (squareLattice J).minimalWallInteriors (hypercubicBox 2 L) x) :
    (squarePlaquetteGraph.induce
      ((squareLattice J).boundaryBonds A : Set (Sym2 (bravais 2).Site))).Preconnected := by
  classical
  obtain ⟨hAL, hxA, hmin⟩ := mem_minimalWallInteriors.1 hA
  set S := (squareLattice J).boundaryBonds A with hS
  rintro ⟨e, he⟩ ⟨e', he'⟩
  let G := squarePlaquetteGraph.induce (S : Set (Sym2 (bravais 2).Site))
  let E := S.filter fun a => ∃ h : a ∈ S, G.Reachable ⟨e, he⟩ ⟨a, h⟩
  have hES : E ⊆ S := Finset.filter_subset _ _
  have heE : e ∈ E := Finset.mem_filter.2 ⟨he, he, .refl _⟩
  obtain ⟨B, hBL, hB⟩ := exists_boundaryBonds_eq_of_forall_squarePlaquetteGraph_adj_mem hAL hES
    fun a ha b hb hab => by
      obtain ⟨-, haS, hr⟩ := Finset.mem_filter.1 ha
      exact Finset.mem_filter.2 ⟨hb, hb,
        hr.trans (SimpleGraph.Adj.reachable (G := G) (u := ⟨a, haS⟩) (v := ⟨b, hb⟩) hab)⟩
  have hSE : S ⊆ E := by
    by_cases hxB : x ∈ B
    · exact hB ▸ hmin B hBL hxB (hB ▸ hES)
    have hC : (squareLattice J).boundaryBonds (symmDiff A B) = S \ E := by
      rw [boundaryBonds_symmDiff, hB, ← hS, symmDiff_of_ge (show E ≤ S from hES)]
    have h := hmin (symmDiff A B) (symmDiff_le_sup.trans (Finset.union_subset hAL hBL))
      (Finset.mem_symmDiff.2 (.inl ⟨hxA, hxB⟩)) (hC ▸ Finset.sdiff_subset)
    rw [hC] at h
    exact ((Finset.mem_sdiff.1 (h he)).2 heE).elim
  obtain ⟨-, _, hr⟩ := Finset.mem_filter.1 (hSE he')
  exact hr

end Physlib.CondensedMatter.IsingModel
