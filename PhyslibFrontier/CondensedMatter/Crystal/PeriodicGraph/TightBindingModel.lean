/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.CondensedMatter.Crystal.PeriodicGraph
public import PhyslibFrontier.CondensedMatter.Crystal.TightBindingModel.EnergyBand
/-!

# Tight binding on a periodic graph

## i. Overview

Each edge of a periodic graph represents a hopping process in either direction.
We take the same real hopping matrix element on every edge. The on-site energy can
vary between sites within the unit cell. This allows the two sublattices of a honeycomb
crystal to represent different atoms.

In the Bloch Hamiltonian each neighbour contributes the phase of its cell.
At zero wave vector the hopping contribution to the row sum therefore depends only
on the hopping parameter and the number of neighbours.

## ii. Key results

- `Crystal.PeriodicGraph.tightBindingModel` : uniform hopping on a periodic graph.
- `Crystal.PeriodicGraph.hamiltonian_tightBindingModel_apply` : the sum over neighbours.
- `Crystal.PeriodicGraph.blochHamiltonian_tightBindingModel_mulVec_apply` : the action
  on amplitudes in one cell.

## iii. Table of contents

- A. Matrix elements
- B. The Hamiltonian on sites
- C. The Bloch Hamiltonian and bands

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (5) (nearest-neighbour term),
  <https://arxiv.org/pdf/0709.1163#page=4>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.PeriodicGraph

open scoped ComplexConjugate Matrix

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  (g : PeriodicGraph C) (V : C.UnitCell → ℝ) (t : ℝ)

/-! ## A. Matrix elements -/

open Classical in
/-- The tight-binding model with on-site energies `V` and hopping matrix element `-t`
between sites joined by an edge of the periodic graph. -/
noncomputable def tightBindingModel : TightBindingModel C where
  matrixElement x y := if x = y then V x.label else if g.toSimpleGraph.Adj x y then -↑t else 0
  matrixElement_vadd a x y := by simp [g.adj_vadd]
  conj_matrixElement x y := by
    by_cases h : x = y
    · simp [h]
    simp only [ite_eq_right h, ite_eq_right (Ne.symm h)]
    rw [g.toSimpleGraph.adj_comm y x]
    split <;> simp
  hasFiniteSupport_matrixElement x := by
    apply (g.toSimpleGraph.neighborFinset x).finite_toSet.insert x |>.subset
    intro y hy
    by_contra h
    simp only [Set.mem_insert_iff, Finset.mem_coe, SimpleGraph.mem_neighborFinset,
      not_or] at h
    simp [Function.mem_support, Ne.symm h.1] at hy
    exact h.2 hy.1

/-- The on-site energy depends only on the label in the unit cell. -/
@[simp] lemma matrixElement_tightBindingModel_self (x : C.Site) :
    (g.tightBindingModel V t).matrixElement x x = V x.label := by
  simp [tightBindingModel]

/-- The hopping matrix element on every edge is minus the hopping parameter. -/
lemma matrixElement_tightBindingModel_of_adj {x y : C.Site} (h : g.toSimpleGraph.Adj x y) :
    (g.tightBindingModel V t).matrixElement x y = -↑t := by
  simp [tightBindingModel, h.ne, h]

/-- There is no hopping between distinct nonadjacent sites. -/
lemma matrixElement_tightBindingModel_of_ne_of_not_adj {x y : C.Site} (hne : x ≠ y)
    (h : ¬g.toSimpleGraph.Adj x y) : (g.tightBindingModel V t).matrixElement x y = 0 := by
  simp [tightBindingModel, hne, h]

/-- All matrix elements of the uniform hopping model are real. -/
@[simp] lemma conj_matrixElement_tightBindingModel (x y : C.Site) :
    conj ((g.tightBindingModel V t).matrixElement x y) =
      (g.tightBindingModel V t).matrixElement x y := by
  simp only [tightBindingModel]
  split_ifs <;> simp

/-! ## B. The Hamiltonian on sites -/

/-- The hopping part of the Hamiltonian sums the amplitudes on neighbouring sites
with weight minus the hopping parameter. -/
lemma hamiltonian_tightBindingModel_apply (ψ : C.Site → ℂ) (x : C.Site) :
    (g.tightBindingModel V t).hamiltonian ψ x =
      V x.label * ψ x - t * ∑ y ∈ g.toSimpleGraph.neighborFinset x, ψ y := by
  classical
  rw [TightBindingModel.hamiltonian_apply,
    finsum_eq_sum_of_support_subset _ (s := insert x (g.toSimpleGraph.neighborFinset x))]
  · rw [Finset.sum_insert (by simp), matrixElement_tightBindingModel_self,
      sub_eq_add_neg, ← neg_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y hy => by
      rw [matrixElement_tightBindingModel_of_adj g V t (by simpa using hy)]
  · intro y hy
    by_contra h
    simp only [Finset.mem_coe, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at h
    simp [Function.mem_support,
      matrixElement_tightBindingModel_of_ne_of_not_adj g V t (Ne.symm h.1) h.2] at hy

/-! ## C. The Bloch Hamiltonian and bands -/

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Embedding C E) [Fintype C.UnitCell]

/-- Each neighbour contributes its amplitude in the reference cell times the Bloch
phase of its own cell to the hopping sum. -/
lemma blochHamiltonian_tightBindingModel_mulVec_apply (k : E) (u : C.UnitCell → ℂ)
    (i : C.UnitCell) :
    ((g.tightBindingModel V t).blochHamiltonian R k *ᵥ u) i =
      V i * u i - t * ∑ y ∈ g.toSimpleGraph.neighborFinset (Site.ref i),
        (R.blochPhase k y.cell : ℂ) * u y.label := by
  rw [← R.blochWave_ref k ((g.tightBindingModel V t).blochHamiltonian R k *ᵥ u) i,
    ← TightBindingModel.hamiltonian_blochWave,
    hamiltonian_tightBindingModel_apply, Embedding.blochWave_ref, Site.label_ref]
  rfl

/-- At zero wave vector the row sum of the Bloch Hamiltonian is the on-site energy
minus the hopping parameter times the number of neighbours. -/
lemma sum_blochHamiltonian_tightBindingModel_zero (i : C.UnitCell) :
    ∑ j, (g.tightBindingModel V t).blochHamiltonian R 0 i j =
      V i - t * (g.toSimpleGraph.degree (Site.ref i) : ℂ) := by
  simpa [Matrix.mulVec, dotProduct] using
    g.blochHamiltonian_tightBindingModel_mulVec_apply V t R 0 (fun _ => 1) i

/-- The bands of the uniform hopping model are even in the wave vector. -/
lemma energyBand_tightBindingModel_neg [DecidableEq C.UnitCell] (k : E) :
    (g.tightBindingModel V t).energyBand R (-k) = (g.tightBindingModel V t).energyBand R k :=
  TightBindingModel.energyBand_neg_of_conj_matrixElement_eq _ R
    (g.conj_matrixElement_tightBindingModel V t) k

end Physlib.CondensedMatter.Crystal.PeriodicGraph
