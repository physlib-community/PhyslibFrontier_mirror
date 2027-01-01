/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.HypercubicGraph
public import Mathlib.Combinatorics.SimpleGraph.Basic
/-!

# Bonds of the square lattice sharing a plaquette

## i. Overview

A plaquette of the square lattice is an elementary square, made of four bonds. Two bonds are
joined here when they are sides of the same plaquette. A domain wall of a two-dimensional spin
system is a set of bonds which is connected in this sense.

## ii. Key results

- `Crystal.squarePlaquetteBonds` : the four sides of a plaquette.
- `Crystal.squarePlaquetteGraph` : bonds sharing a plaquette.
- `Crystal.squarePlaquetteGraph_degree_le` : a bond shares a plaquette with at most six others.
- `Crystal.natAbs_squareBondColumn_sub_le_length` : how far a walk through plaquettes reaches.

## iii. Table of contents

- A. Plaquettes
- B. The graph of bonds
- C. The number of neighbouring bonds
- D. Columns of bonds

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

/-! ## A. Plaquettes -/

/-- The four sides of the plaquette whose lower left corner is the site `p`. -/
def squarePlaquetteBonds (p : (bravais 2).Site) : Finset (Sym2 (bravais 2).Site) :=
  Finset.univ.image fun q : Fin 2 × Fin 2 =>
    latticeBond ((Pi.single q.1.rev (q.2 : ℤ) : Fin 2 → ℤ) +ᵥ p) q.1

/-- The bonds leaving the lower left corner of a plaquette are sides of it. -/
lemma latticeBond_mem_squarePlaquetteBonds (p : (bravais 2).Site) (j : Fin 2) :
    latticeBond p j ∈ squarePlaquetteBonds p :=
  Finset.mem_image.2 ⟨(j, 0), Finset.mem_univ _, by simp⟩

/-- The two bonds opposite the lower left corner of a plaquette are sides of it. -/
lemma latticeBond_vadd_mem_squarePlaquetteBonds (p : (bravais 2).Site) (j : Fin 2) :
    latticeBond ((Pi.single j.rev 1 : Fin 2 → ℤ) +ᵥ p) j ∈ squarePlaquetteBonds p :=
  Finset.mem_image.2 ⟨(j, 1), Finset.mem_univ _, rfl⟩

/-- A plaquette has at most four sides. -/
lemma card_squarePlaquetteBonds_le (p : (bravais 2).Site) : (squarePlaquetteBonds p).card ≤ 4 :=
  Finset.card_image_le.trans (by simp)

/-- A bond is a side only of the plaquette starting at its first end and of the plaquette one
step back across it. -/
lemma eq_or_eq_of_latticeBond_mem_squarePlaquetteBonds {p y : (bravais 2).Site} {j : Fin 2}
    (h : latticeBond y j ∈ squarePlaquetteBonds p) :
    p = y ∨ p = (Pi.single j.rev (-1) : Fin 2 → ℤ) +ᵥ y := by
  obtain ⟨⟨i, q⟩, -, h⟩ := Finset.mem_image.1 h
  obtain ⟨rfl, rfl⟩ := latticeBond_inj.1 h
  fin_cases q
  · exact .inl (by simp)
  · refine .inr ?_
    rw [← add_vadd]
    simp [Pi.single_neg]

/-! ## B. The graph of bonds -/

/-- The graph joining two different bonds of the square lattice which are sides of a common
plaquette. -/
def squarePlaquetteGraph : SimpleGraph (Sym2 (bravais 2).Site) :=
  .fromRel fun e e' => ∃ p, e ∈ squarePlaquetteBonds p ∧ e' ∈ squarePlaquetteBonds p

/-- Two bonds of the square lattice are joined in the plaquette graph exactly when they are
different sides of a common plaquette. -/
lemma squarePlaquetteGraph_adj {e e' : Sym2 (bravais 2).Site} :
    squarePlaquetteGraph.Adj e e' ↔
      e ≠ e' ∧ ∃ p, e ∈ squarePlaquetteBonds p ∧ e' ∈ squarePlaquetteBonds p := by
  simp only [squarePlaquetteGraph, SimpleGraph.fromRel_adj,
    and_comm (a := e' ∈ squarePlaquetteBonds _), or_self]

/-! ## C. The number of neighbouring bonds -/

/-- The bonds sharing a plaquette with a given bond are among at most six bonds. -/
lemma exists_card_le_six_forall_squarePlaquetteGraph_adj_mem (e : Sym2 (bravais 2).Site) :
    ∃ s : Finset (Sym2 (bravais 2).Site), s.card ≤ 6 ∧
      ∀ e', squarePlaquetteGraph.Adj e e' → e' ∈ s := by
  by_cases he : ∃ y j, latticeBond y j = e
  swap
  · refine ⟨∅, by simp, fun e' h => (he ?_).elim⟩
    obtain ⟨-, p, hp, -⟩ := squarePlaquetteGraph_adj.1 h
    obtain ⟨q, -, hq⟩ := Finset.mem_image.1 hp
    exact ⟨_, _, hq⟩
  obtain ⟨y, j, rfl⟩ := he
  have hcard (p) (hp : latticeBond y j ∈ squarePlaquetteBonds p) :
      ((squarePlaquetteBonds p).erase (latticeBond y j)).card ≤ 3 := by
    rw [Finset.card_erase_of_mem hp]
    exact Nat.sub_le_sub_right (card_squarePlaquetteBonds_le p) 1
  have hback : latticeBond y j ∈
      squarePlaquetteBonds ((Pi.single j.rev (-1) : Fin 2 → ℤ) +ᵥ y) := by
    have h := latticeBond_vadd_mem_squarePlaquetteBonds
      ((Pi.single j.rev (-1) : Fin 2 → ℤ) +ᵥ y) j
    rwa [← add_vadd, ← Pi.single_add, add_neg_cancel, Pi.single_zero, zero_vadd] at h
  refine ⟨(squarePlaquetteBonds y).erase (latticeBond y j) ∪
    (squarePlaquetteBonds ((Pi.single j.rev (-1) : Fin 2 → ℤ) +ᵥ y)).erase (latticeBond y j),
    (Finset.card_union_le _ _).trans (add_le_add
      (hcard _ (latticeBond_mem_squarePlaquetteBonds y j)) (hcard _ hback)), fun e' h => ?_⟩
  obtain ⟨hne, p, hp, hp'⟩ := squarePlaquetteGraph_adj.1 h
  rcases eq_or_eq_of_latticeBond_mem_squarePlaquetteBonds hp with rfl | rfl
  · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hne.symm, hp'⟩)
  · exact Finset.mem_union_right _ (Finset.mem_erase.2 ⟨hne.symm, hp'⟩)

noncomputable instance : squarePlaquetteGraph.LocallyFinite := fun e =>
  Set.Finite.fintype <| by
    obtain ⟨s, -, hs⟩ := exists_card_le_six_forall_squarePlaquetteGraph_adj_mem e
    exact s.finite_toSet.subset hs

/-- Each bond of the square lattice shares a plaquette with at most six other bonds. -/
lemma squarePlaquetteGraph_degree_le (e : Sym2 (bravais 2).Site) :
    squarePlaquetteGraph.degree e ≤ 6 := by
  obtain ⟨s, hcard, hs⟩ := exists_card_le_six_forall_squarePlaquetteGraph_adj_mem e
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact (Finset.card_le_card fun e' h =>
    hs e' ((SimpleGraph.mem_neighborFinset _ _ _).1 h)).trans hcard

/-! ## D. Columns of bonds -/

/-- The column of a bond of the square lattice, the smaller of the first coordinates of its two
ends. -/
def squareBondColumn : Sym2 (bravais 2).Site → ℤ :=
  Sym2.lift ⟨fun a b => min (a.cell 0) (b.cell 0), fun _ _ => min_comm _ _⟩

/-- The column of a bond along a lattice axis is the first coordinate of its starting site. -/
@[simp] lemma squareBondColumn_latticeBond (y : (bravais 2).Site) (j : Fin 2) :
    squareBondColumn (latticeBond y j) = y.cell 0 := by
  simp [squareBondColumn, latticeBond, Pi.single_apply]
  split_ifs <;> omega

/-- The sides of a plaquette lie in the column of its lower left corner or in the next one. -/
lemma le_squareBondColumn_and_squareBondColumn_le_of_mem_squarePlaquetteBonds {p : (bravais 2).Site}
    {e : Sym2 (bravais 2).Site} (he : e ∈ squarePlaquetteBonds p) :
    p.cell 0 ≤ squareBondColumn e ∧ squareBondColumn e ≤ p.cell 0 + 1 := by
  obtain ⟨⟨i, q⟩, -, rfl⟩ := Finset.mem_image.1 he
  rw [squareBondColumn_latticeBond]
  fin_cases i <;> fin_cases q <;> simp [add_comm]

/-- Along a walk through bonds sharing plaquettes, the column changes by at most the length of
the walk. -/
lemma natAbs_squareBondColumn_sub_le_length {e e' : Sym2 (bravais 2).Site}
    (w : squarePlaquetteGraph.Walk e e') :
    (squareBondColumn e' - squareBondColumn e).natAbs ≤ w.length := by
  induction w with
  | nil => simp
  | cons h w ih =>
    obtain ⟨-, p, hp, hp'⟩ := squarePlaquetteGraph_adj.1 h
    have := le_squareBondColumn_and_squareBondColumn_le_of_mem_squarePlaquetteBonds hp
    have := le_squareBondColumn_and_squareBondColumn_le_of_mem_squarePlaquetteBonds hp'
    rw [SimpleGraph.Walk.length_cons]
    omega

end Physlib.CondensedMatter.Crystal
