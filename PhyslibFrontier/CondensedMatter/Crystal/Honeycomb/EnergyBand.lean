/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.DiracPoint
public import PhyslibFrontier.CondensedMatter.Crystal.TightBindingModel.EnergyBand
/-!

# Time reversal in the energy bands of a honeycomb crystal

## i. Overview

Time reversal exchanges the two valleys of graphene. For real hopping the dispersion around
one valley determines the dispersion around the other. This relation does not require the two
bands to touch at either valley.

## ii. Key results

- `Crystal.TightBindingModel.energyBand_honeycombDiracPoint_K_add` : opposite displacements
  from the two valley centres give the same energies for real hopping amplitudes.

## iii. Table of contents

- A. The two valleys

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (3) (the valley centres),
  <https://arxiv.org/pdf/0709.1163#page=4>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.TightBindingModel

open scoped ComplexConjugate

variable (T : TightBindingModel Crystal.honeycomb) {a : ℝ}

/-! ## A. The two valleys -/

/-- For a real-space tight-binding Hamiltonian with real matrix elements on the honeycomb crystal
with carbon-carbon distance `a`, opposite wave vector shifts from the two valley centres give
equal energies in each band. -/
lemma energyBand_honeycombDiracPoint_K_add (ha : a ≠ 0)
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y)
    (q : EuclideanSpace ℝ (Fin 2)) :
    T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K + q) =
      T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K' - q) := by
  rw [← T.energyBand_neg_of_conj_matrixElement_eq (Embedding.honeycomb a) h, neg_add,
    sub_eq_add_neg]
  apply T.energyBand_eq_of_blochPhase_eq
  rw [Embedding.blochPhase_add, Embedding.blochPhase_add,
    Embedding.blochPhase_neg_honeycombDiracPoint_K ha]

/-- For a real-space tight-binding Hamiltonian with real matrix elements on the honeycomb crystal
with carbon-carbon distance `a`, the two valley centres have the same energy in each band. -/
lemma energyBand_honeycombDiracPoint_K_eq_K' (ha : a ≠ 0)
    (h : ∀ x y, conj (T.matrixElement x y) = T.matrixElement x y) :
    T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K) =
      T.energyBand (Embedding.honeycomb a) (Embedding.honeycombDiracPoint a .K') := by
  simpa using T.energyBand_honeycombDiracPoint_K_add ha h 0

end Physlib.CondensedMatter.Crystal.TightBindingModel
