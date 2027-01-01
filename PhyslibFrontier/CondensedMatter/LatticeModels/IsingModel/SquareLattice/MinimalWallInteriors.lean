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
connected through plaquettes. A wall around a site crosses the ray leaving the site along the first
lattice axis. Because the wall is connected, it crosses the ray within as many steps as it has
bonds.

## ii. Key results

- `IsingModel.preconnected_boundaryBonds_of_mem_minimalWallInteriors` : minimal walls are
  connected.
- `IsingModel.exists_lt_card_latticeBond_mem_boundaryBonds` : a minimal wall of perimeter `n`
  crosses the first ray within `n` steps of the site.

## iii. Table of contents

- A. Connectedness of minimal walls
- B. Where a wall crosses a lattice axis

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

/-! ## B. Where a wall crosses a lattice axis -/

/-- A minimal wall of perimeter `n` around a site contains one of the first `n` bonds which cross
the ray leaving the site along the first lattice axis. -/
lemma exists_lt_card_latticeBond_mem_boundaryBonds
    (hA : A ∈ (squareLattice J).minimalWallInteriors (hypercubicBox 2 L) x) :
    ∃ k < ((squareLattice J).boundaryBonds A).card,
      latticeBond ((Pi.single 0 (k : ℤ) : Fin 2 → ℤ) +ᵥ x) 0 ∈
        (squareLattice J).boundaryBonds A := by
  have hxA := (mem_minimalWallInteriors.1 hA).2.1
  obtain ⟨k, hk, hk'⟩ := exists_vadd_mem_and_succ_vadd_notMem hxA 0 1
  obtain ⟨m, hm, hm'⟩ := exists_vadd_mem_and_succ_vadd_notMem hxA 0 (-1)
  simp only [Units.val_one, mul_one, Units.val_neg, mul_neg] at hk hk' hm hm'
  have hr : latticeBond ((Pi.single 0 (k : ℤ) : Fin 2 → ℤ) +ᵥ x) 0 ∈
      (squareLattice J).boundaryBonds A := by
    rw [latticeBond_mem_squareLattice_boundaryBonds, ← add_vadd, ← Pi.single_add, add_comm,
      ← Nat.cast_add_one]
    exact fun h => hk' (h.1 hk)
  have hl : latticeBond ((Pi.single 0 (-((m + 1 : ℕ) : ℤ)) : Fin 2 → ℤ) +ᵥ x) 0 ∈
      (squareLattice J).boundaryBonds A := by
    rw [latticeBond_mem_squareLattice_boundaryBonds, ← add_vadd, ← Pi.single_add,
      show (1 : ℤ) + -((m + 1 : ℕ) : ℤ) = -(m : ℤ) by omega]
    exact fun h => hm' (h.2 hm)
  obtain ⟨p, hp⟩ :=
    (preconnected_boundaryBonds_of_mem_minimalWallInteriors hA ⟨_, hl⟩ ⟨_, hr⟩).exists_isPath
  have hlength := hp.length_lt
  have hcolumn := natAbs_squareBondColumn_sub_le_length
    (p.map (SimpleGraph.Embedding.induce _).toHom)
  refine ⟨k, ?_, hr⟩
  rw [SimpleGraph.Walk.length_map] at hcolumn
  simp at hlength hcolumn
  omega

end Physlib.CondensedMatter.IsingModel
