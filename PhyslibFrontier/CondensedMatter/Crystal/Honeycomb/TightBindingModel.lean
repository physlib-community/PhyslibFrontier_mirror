/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.NearestNeighbourGraph
public import PhyslibFrontier.CondensedMatter.Crystal.PeriodicGraph.TightBindingModel
/-!

# Nearest-neighbour tight binding on the honeycomb crystal

## i. Overview

In the nearest-neighbour model of graphene an electron hops only between the two
sublattices. The diagonal entries of the Bloch Hamiltonian are the on-site energies.
We allow different energies on the two sublattices to include inequivalent atoms.

The off-diagonal entry in the first row contains three Bloch phases. The bond within
the cell contributes a phase of one. The other bonds contribute the phases of the two
primitive translations. The reverse hops give the complex conjugate in the second row.

## ii. Key results

- `Crystal.honeycombTightBindingModel` : nearest-neighbour hopping on the honeycomb crystal.
- `Crystal.blochHamiltonian_honeycombTightBindingModel_A_B` : hopping from B to A.
- `Crystal.blochHamiltonian_honeycombTightBindingModel_B_A` : hopping from A to B.

## iii. Table of contents

- A. Nearest-neighbour model
- B. Action on cell amplitudes
- C. Entries of the Bloch Hamiltonian

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (5) (nearest-neighbour term),
  <https://arxiv.org/pdf/0709.1163#page=4>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

open HoneycombSublattice
open scoped ComplexConjugate Matrix

variable (V : honeycomb.UnitCell → ℝ) (t : ℝ)

/-! ## A. Nearest-neighbour model -/

/-- The honeycomb tight-binding model with sublattice energies `V` and nearest-neighbour
hopping matrix element `-t`. Taking both energies to be zero gives the nearest-neighbour
model of graphene. -/
noncomputable def honeycombTightBindingModel : TightBindingModel honeycomb :=
  honeycombNearestNeighbourGraph.tightBindingModel V t

/-- All matrix elements of the nearest-neighbour honeycomb model are real. -/
@[simp] lemma conj_matrixElement_honeycombTightBindingModel (x y : honeycomb.Site) :
    conj ((honeycombTightBindingModel V t).matrixElement x y) =
      (honeycombTightBindingModel V t).matrixElement x y :=
  honeycombNearestNeighbourGraph.conj_matrixElement_tightBindingModel V t x y

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Embedding honeycomb E) (k : E)

/-! ## B. Action on cell amplitudes -/

/-- The hopping contribution on sublattice A comes from the B sites in the reference
cell and the two cells reached by the primitive translations. -/
lemma blochHamiltonian_honeycombTightBindingModel_mulVec_A (u : honeycomb.UnitCell → ℂ) :
    ((honeycombTightBindingModel V t).blochHamiltonian R k *ᵥ u) A =
      V A * u A - t * (1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1]) * u B := by
  rw [honeycombTightBindingModel,
    honeycombNearestNeighbourGraph.blochHamiltonian_tightBindingModel_mulVec_apply V t R k u A,
    honeycombNearestNeighbourGraph_neighborFinset_A, zero_add, zero_add,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp
    ring
  all_goals simp [Site.ext_iff, funext_iff, Fin.forall_fin_two]

/-- The hopping contribution on sublattice B comes from the A sites in the reference
cell and the two cells reached by the negative primitive translations. -/
lemma blochHamiltonian_honeycombTightBindingModel_mulVec_B (u : honeycomb.UnitCell → ℂ) :
    ((honeycombTightBindingModel V t).blochHamiltonian R k *ᵥ u) B =
      V B * u B - t * (1 + (R.blochPhase k (-![1, 0]) : ℂ) +
        R.blochPhase k (-![0, 1])) * u A := by
  rw [honeycombTightBindingModel,
    honeycombNearestNeighbourGraph.blochHamiltonian_tightBindingModel_mulVec_apply V t R k u B,
    honeycombNearestNeighbourGraph_neighborFinset_B, zero_sub, zero_sub,
    Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
  · simp
    ring
  all_goals simp [Site.ext_iff, funext_iff, Fin.forall_fin_two]

/-! ## C. Entries of the Bloch Hamiltonian -/

/-- The diagonal Bloch Hamiltonian entry on either sublattice is its on-site energy. -/
@[simp] lemma blochHamiltonian_honeycombTightBindingModel_self (i : honeycomb.UnitCell) :
    (honeycombTightBindingModel V t).blochHamiltonian R k i i = V i := by
  cases i
  · simpa [Matrix.mulVec, dotProduct, sum_honeycomb_unitCell] using
      blochHamiltonian_honeycombTightBindingModel_mulVec_A V t R k
        (fun i => match i with | A => 1 | B => 0)
  · simpa [Matrix.mulVec, dotProduct, sum_honeycomb_unitCell] using
      blochHamiltonian_honeycombTightBindingModel_mulVec_B V t R k
        (fun i => match i with | A => 0 | B => 1)

/-- The honeycomb Bloch Hamiltonian entry from sublattice B to sublattice A is the sum of
three cell phases weighted by the nearest-neighbour matrix element. -/
lemma blochHamiltonian_honeycombTightBindingModel_A_B :
    (honeycombTightBindingModel V t).blochHamiltonian R k A B =
      -↑t * (1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1]) := by
  simpa [Matrix.mulVec, dotProduct, sum_honeycomb_unitCell, neg_mul] using
    blochHamiltonian_honeycombTightBindingModel_mulVec_A V t R k
        (fun i => match i with | A => 0 | B => 1)

/-- The honeycomb Bloch Hamiltonian entry from sublattice A to sublattice B is the complex
conjugate of the entry for the reverse hops. -/
lemma blochHamiltonian_honeycombTightBindingModel_B_A :
    (honeycombTightBindingModel V t).blochHamiltonian R k B A =
      conj (-↑t * (1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1])) := by
  rw [← blochHamiltonian_honeycombTightBindingModel_A_B]
  exact ((honeycombTightBindingModel V t).isHermitian_blochHamiltonian R k).apply B A |>.symm

/-- The trace of the nearest-neighbour honeycomb Bloch Hamiltonian is the sum of the
sublattice energies. -/
lemma trace_blochHamiltonian_honeycombTightBindingModel :
    ((honeycombTightBindingModel V t).blochHamiltonian R k).trace = V A + (V B : ℂ) := by
  simp [Matrix.trace, sum_honeycomb_unitCell]

/-- Nearest-neighbour hopping reduces the determinant of the honeycomb Bloch Hamiltonian
from the product of the sublattice energies by the squared magnitude of the
intersublattice coupling. -/
lemma det_blochHamiltonian_honeycombTightBindingModel :
    ((honeycombTightBindingModel V t).blochHamiltonian R k).det =
      ↑(V A * V B - ‖(honeycombTightBindingModel V t).blochHamiltonian R k A B‖ ^ 2) := by
  let e : Fin 2 ≃ honeycomb.UnitCell :=
    { toFun := ![A, B]
      invFun := fun i => match i with | A => 0 | B => 1
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; cases i <;> rfl }
  have h₀ : e 0 = A := rfl
  have h₁ : e 1 = B := rfl
  rw [← Matrix.det_submatrix_equiv_self e, Matrix.det_fin_two]
  simp only [Matrix.submatrix_apply, h₀, h₁,
    blochHamiltonian_honeycombTightBindingModel_self V t R k A,
    blochHamiltonian_honeycombTightBindingModel_self V t R k B,
    blochHamiltonian_honeycombTightBindingModel_B_A,
    blochHamiltonian_honeycombTightBindingModel_A_B, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_mul]

end Physlib.CondensedMatter.Crystal
