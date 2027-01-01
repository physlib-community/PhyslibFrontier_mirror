/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.HasWallCountBound
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.SquareLattice.MinimalWallInteriors
import PhyslibFrontier.Mathematics.ForMathlib.Combinatorics.SimpleGraph.ConnectedSets
/-!

# Counting domain walls on the square lattice

## i. Overview

The Peierls argument needs the number of minimal walls of perimeter `n` around a site to grow at
most exponentially in `n`. Such a wall is connected through plaquettes, so it contains one of the
first `n` bonds crossing the ray leaving the site along the first lattice axis. A bond shares a
plaquette with at most six others. There are therefore at most `36 ^ (n - 1)` walls through each of
these `n` crossing bonds. A finite set of sites is determined by its boundary, so there are at most
`72 ^ n` interiors of perimeter `n`.

## ii. Key results

- `IsingModel.squareLattice_hasWallCountBound` : at most `72 ^ n` minimal walls of perimeter `n`
  surround a site in a box.
- `IsingModel.exists_squareLattice_hasWallCountBound` : every finite region lies in a box with
  this bound.

## iii. Table of contents

- A. The number of walls

## iv. References

* R. Peierls, On Ising's model of ferromagnetism, Math. Proc. Camb. Philos. Soc. 32 (1936),
  pp. 477–481, <https://doi.org/10.1017/S0305004100019174> (the argument that counts the domain
  walls of a given length around a spin). [ref: peierls_1936]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open Crystal

/-! ## A. The number of walls -/

/-- At most `72 ^ n` minimal walls of perimeter `n` surround a site in a box of the square
lattice. -/
lemma squareLattice_hasWallCountBound (J : ℝ) (L : ℕ) (x : (bravais 2).Site) :
    (squareLattice J).HasWallCountBound (hypercubicBox 2 L) x 72 := by
  classical
  have hconn : (squareLattice J).graph.Preconnected := hypercubicGraph_connected.preconnected
  refine ⟨fun A hA => ?_, fun n => ?_⟩
  · rw [← Finset.ne_empty_iff_nonempty, Ne, boundaryBonds_eq_empty_iff hconn]
    exact Finset.ne_empty_of_mem (mem_minimalWallInteriors.1 hA).2.1
  set F := ((squareLattice J).minimalWallInteriors (hypercubicBox 2 L) x).filter fun A =>
    ((squareLattice J).boundaryBonds A).card = n
  let W (k : ℕ) := (F.image (squareLattice J).boundaryBonds).filter fun S =>
    latticeBond ((Pi.single 0 (k : ℤ) : Fin 2 → ℤ) +ᵥ x) 0 ∈ S
  have hW (k : ℕ) : (W k).card ≤ 36 ^ (n - 1) := by
    rw [show 36 ^ (n - 1) = 6 ^ (2 * (n - 1)) by rw [pow_mul]; norm_num]
    refine SimpleGraph.card_le_pow_of_forall_mem_preconnected squarePlaquetteGraph_degree_le
      (latticeBond ((Pi.single 0 (k : ℤ) : Fin 2 → ℤ) +ᵥ x) 0) _ fun S hS => ?_
    obtain ⟨hS, hb⟩ := Finset.mem_filter.1 hS
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨hA, hn⟩ := Finset.mem_filter.1 hA
    exact ⟨hb, hn, preconnected_boundaryBonds_of_mem_minimalWallInteriors hA⟩
  have hcard : F.card ≤ n * 36 ^ (n - 1) := by
    rw [← Finset.card_image_of_injective F (boundaryBonds_injective hconn)]
    refine (Finset.card_le_card (t := (Finset.range n).biUnion W) fun S hS => ?_).trans
      ((Finset.card_biUnion_le_card_mul _ _ _ fun k _ => hW k).trans_eq
        (by rw [Finset.card_range]))
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hS
    obtain ⟨hA', hn⟩ := Finset.mem_filter.1 hA
    obtain ⟨k, hk, hb⟩ := exists_lt_card_latticeBond_mem_boundaryBonds hA'
    exact Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 (hn ▸ hk),
      Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hA, hb⟩⟩
  have hpow : n * 36 ^ (n - 1) ≤ 72 ^ n :=
    calc n * 36 ^ (n - 1) ≤ 2 ^ n * 36 ^ n :=
          Nat.mul_le_mul n.lt_two_pow_self.le (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le n 1))
      _ = 72 ^ n := (mul_pow 2 36 n).symm
  exact_mod_cast hcard.trans hpow

/-- Every finite region of the square lattice lies in a finite volume with at most `72 ^ n`
minimal walls of perimeter `n` around a given site. -/
lemma exists_squareLattice_hasWallCountBound (J : ℝ) (x : (bravais 2).Site)
    (Δ : Finset (bravais 2).Site) :
    ∃ Λ : Finset (bravais 2).Site, Δ ⊆ Λ ∧ (squareLattice J).HasWallCountBound Λ x 72 := by
  obtain ⟨L, hL⟩ := exists_subset_hypercubicBox Δ
  exact ⟨_, hL, squareLattice_hasWallCountBound J L x⟩

end Physlib.CondensedMatter.IsingModel
