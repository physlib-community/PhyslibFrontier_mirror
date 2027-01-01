/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.HypercubicBox
public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.SquarePlaquetteGraph
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.BoundaryBonds
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.SquareLattice.Basic
import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Group.Action.Basic
import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Instances.ZMod
/-!

# Boundary bonds on the square lattice

## i. Overview

A domain wall on the square lattice is made of the bonds with exactly one end in a set of sites.
Each of these bonds is a step along one of the two lattice axes. A set of wall bonds meeting every
plaquette an even number of times is itself the boundary of a set of sites. A part of a wall which
is closed under sharing plaquettes is therefore a wall.

## ii. Key results

- `IsingModel.latticeBond_mem_squareLattice_boundaryBonds` : when a lattice bond is a boundary
  bond.
- `IsingModel.exists_boundaryBonds_eq_of_forall_squarePlaquetteGraph_adj_mem` : a piece of a
  wall closed under sharing plaquettes is a wall.

## iii. Table of contents

- A. Boundary bonds as lattice bonds
- B. Pieces of walls

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open Crystal

variable {J : ℝ} {L : ℕ} {A : Finset (bravais 2).Site} {E : Finset (Sym2 (bravais 2).Site)}

/-! ## A. Boundary bonds as lattice bonds -/

/-- A bond of the square lattice lies on the boundary of a set of sites exactly when one of its
ends is in the set and the other is not. -/
lemma latticeBond_mem_squareLattice_boundaryBonds {y : (bravais 2).Site} {j : Fin 2} :
    latticeBond y j ∈ (squareLattice J).boundaryBonds A ↔
      ¬ (y ∈ A ↔ (Pi.single j 1 : Fin 2 → ℤ) +ᵥ y ∈ A) := by
  rw [latticeBond, mk_mem_boundaryBonds, squareLattice_graph]
  exact and_iff_right (hypercubicGraph_adj_vadd y j 1)

/-- Every boundary bond of a set of sites of the square lattice is a lattice bond. -/
lemma exists_latticeBond_eq_of_mem_boundaryBonds {e : Sym2 (bravais 2).Site}
    (he : e ∈ (squareLattice J).boundaryBonds A) : ∃ y j, latticeBond y j = e := by
  induction e using Sym2.ind with
  | _ a b => exact exists_latticeBond_eq (mk_mem_boundaryBonds.1 he).1

/-! ## B. Pieces of walls -/

/-- A part of a wall closed under sharing plaquettes has an even number of bonds on every
plaquette. -/
lemma ite_latticeBond_mem_add_eq_of_forall_squarePlaquetteGraph_adj_mem
    (hE : E ⊆ (squareLattice J).boundaryBonds A)
    (hclosed : ∀ e ∈ E, ∀ e' ∈ (squareLattice J).boundaryBonds A,
      squarePlaquetteGraph.Adj e e' → e' ∈ E) (y : (bravais 2).Site) :
    let ω (j : Fin 2) (z : (bravais 2).Site) : ZMod 2 := if latticeBond z j ∈ E then 1 else 0
    ω 0 y + ω 1 ((Pi.single 0 1 : Fin 2 → ℤ) +ᵥ y) =
      ω 1 y + ω 0 ((Pi.single 1 1 : Fin 2 → ℤ) +ᵥ y) := by
  intro ω
  have hmem : ∀ e ∈ squarePlaquetteBonds y, ∀ e' ∈ squarePlaquetteBonds y,
      e ∈ E → (e' ∈ E ↔ e' ∈ (squareLattice J).boundaryBonds A) := by
    refine fun e he e' he' heE => ⟨fun h => hE h, fun h => ?_⟩
    rcases eq_or_ne e e' with rfl | hne
    · exact heE
    · exact hclosed e heE e' h (squarePlaquetteGraph_adj.2 ⟨hne, y, he, he'⟩)
  have h₁ := latticeBond_mem_squarePlaquetteBonds y 0
  have h₂ : latticeBond ((Pi.single 0 1 : Fin 2 → ℤ) +ᵥ y) 1 ∈ squarePlaquetteBonds y :=
    latticeBond_vadd_mem_squarePlaquetteBonds y 1
  have h₃ := latticeBond_mem_squarePlaquetteBonds y 1
  have h₄ : latticeBond ((Pi.single 1 1 : Fin 2 → ℤ) +ᵥ y) 0 ∈ squarePlaquetteBonds y :=
    latticeBond_vadd_mem_squarePlaquetteBonds y 0
  by_cases hne : ∃ e ∈ squarePlaquetteBonds y, e ∈ E
  · obtain ⟨e, he, heE⟩ := hne
    let χ (z : (bravais 2).Site) : ZMod 2 := if z ∈ A then 1 else 0
    have hω (j : Fin 2) (z) (h : latticeBond z j ∈ squarePlaquetteBonds y) :
        ω j z = χ z + χ ((Pi.single j 1 : Fin 2 → ℤ) +ᵥ z) := by
      simp only [ω, χ, hmem e he _ h heE, latticeBond_mem_squareLattice_boundaryBonds]
      by_cases a : z ∈ A <;> by_cases b : (Pi.single j 1 : Fin 2 → ℤ) +ᵥ z ∈ A <;>
        simp [a, b, CharTwo.add_self_eq_zero]
    have hcorner : (Pi.single 0 1 : Fin 2 → ℤ) +ᵥ ((Pi.single 1 1 : Fin 2 → ℤ) +ᵥ y) =
        (Pi.single 1 1 : Fin 2 → ℤ) +ᵥ ((Pi.single 0 1 : Fin 2 → ℤ) +ᵥ y) := by
      rw [← add_vadd, add_comm, add_vadd]
    have htwo : (2 : ZMod 2) = 0 := by decide
    rw [hω 0 y h₁, hω 1 _ h₂, hω 1 y h₃, hω 0 _ h₄, hcorner]
    linear_combination (χ ((Pi.single 0 1 : Fin 2 → ℤ) +ᵥ y) -
      χ ((Pi.single 1 1 : Fin 2 → ℤ) +ᵥ y)) * htwo
  · push Not at hne
    simp only [ω, ite_eq_right (hne _ h₁), ite_eq_right (hne _ h₂), ite_eq_right (hne _ h₃),
      ite_eq_right (hne _ h₄)]

/-- A part of the boundary of a region in a box that is closed under sharing plaquettes is the
boundary of another region in the box. -/
lemma exists_boundaryBonds_eq_of_forall_squarePlaquetteGraph_adj_mem
    (hA : A ⊆ hypercubicBox 2 L) (hE : E ⊆ (squareLattice J).boundaryBonds A)
    (hclosed : ∀ e ∈ E, ∀ e' ∈ (squareLattice J).boundaryBonds A,
      squarePlaquetteGraph.Adj e e' → e' ∈ E) :
    ∃ B ⊆ hypercubicBox 2 L, (squareLattice J).boundaryBonds B = E := by
  let ω (j : Fin 2) (y : (bravais 2).Site) : ZMod 2 := if latticeBond y j ∈ E then 1 else 0
  have hout {y j} (hy : y ∉ hypercubicBox 2 L)
      (hy' : (Pi.single j 1 : Fin 2 → ℤ) +ᵥ y ∉ hypercubicBox 2 L) : ω j y = 0 := by
    refine ite_eq_right fun h => latticeBond_mem_squareLattice_boundaryBonds.1 (hE h) ?_
    exact iff_of_false (fun h => hy (hA h)) fun h => hy' (hA h)
  have hvanish (j : Fin 2) (y : (bravais 2).Site) :
      ∀ᶠ k : ℕ in Filter.atTop, ω j (k • (Pi.single 0 1 : Fin 2 → ℤ) +ᵥ y) = 0 := by
    refine Filter.eventually_atTop.2 ⟨L + (y.cell 0).natAbs + 2, fun k hk =>
      hout (fun h => ?_) fun h => ?_⟩
    · have := mem_hypercubicBox.1 h 0
      simp at this
      omega
    · have := mem_hypercubicBox.1 h 0
      fin_cases j <;> simp at this <;> omega
  obtain ⟨f, hfu, hfv, hf0⟩ := exists_vadd_sub_eq_of_add_eq_add
    (Pi.single 0 1 : Fin 2 → ℤ) (Pi.single 1 1) (ω 0) (ω 1)
    (ite_latticeBond_mem_add_eq_of_forall_squarePlaquetteGraph_adj_mem hE hclosed)
    (hvanish 0) (hvanish 1)
  have hsupport (y : (bravais 2).Site) (hy : y ∉ hypercubicBox 2 L) : f y = 0 := by
    refine eq_zero_of_notMem_hypercubicBox (fun z hz => hf0 z fun k => hout (hz k) ?_)
      (fun z hz hz' => sub_eq_zero.1 ((hfv z).trans (hout hz hz'))) hy
    rw [← add_vadd, ← succ_nsmul']
    exact hz _
  let B := (hypercubicBox 2 L).filter fun y => f y = 1
  have hB (y : (bravais 2).Site) : y ∈ B ↔ f y = 1 := by
    rw [Finset.mem_filter, and_iff_right_iff_imp]
    intro h
    by_contra hy
    rw [hsupport y hy] at h
    exact zero_ne_one h
  refine ⟨B, Finset.filter_subset _ _, ?_⟩
  have hbond (y : (bravais 2).Site) (j : Fin 2) :
      latticeBond y j ∈ (squareLattice J).boundaryBonds B ↔ latticeBond y j ∈ E := by
    have hf : f ((Pi.single j 1 : Fin 2 → ℤ) +ᵥ y) - f y = ω j y := by
      fin_cases j
      exacts [hfu y, hfv y]
    rw [latticeBond_mem_squareLattice_boundaryBonds, hB, hB,
      show (latticeBond y j ∈ E) ↔ ω j y = 1 by simp [ω], ← hf]
    generalize f ((Pi.single j 1 : Fin 2 → ℤ) +ᵥ y) = b
    generalize f y = a
    revert a b
    decide
  ext e
  constructor <;> intro he
  · obtain ⟨y, j, rfl⟩ := exists_latticeBond_eq_of_mem_boundaryBonds he
    exact (hbond y j).1 he
  · obtain ⟨y, j, rfl⟩ := exists_latticeBond_eq_of_mem_boundaryBonds (hE he)
    exact (hbond y j).2 he

end Physlib.CondensedMatter.IsingModel
