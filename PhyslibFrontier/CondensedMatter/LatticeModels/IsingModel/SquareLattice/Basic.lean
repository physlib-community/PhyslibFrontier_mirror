/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.HypercubicGraph
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.Basic
/-!

# The Ising model on the square lattice

## i. Overview

The sites of the square lattice are labelled by two integers. Each spin interacts with the spins
at its four nearest neighbours. All bonds have the same coupling constant, and there is no
external magnetic field. This is the two-dimensional Ising model.

A finite region has at most four bonds for each of its sites. The magnitude of its energy per site
is therefore at most four times the magnitude of the coupling constant.

The lattice looks the same from every site. Translating a region, its spins and its boundary
condition together therefore changes neither the energy nor the partition function.

## ii. Key results

- `IsingModel.squareLattice` : the Ising model on the square lattice.
- `IsingModel.squareLattice_degree` : every site has four nearest neighbours.
- `IsingModel.abs_squareLattice_energy_le` : the energy of a region grows at most in proportion
  to the number of its sites.
- `IsingModel.squareLattice_energy_image_vadd` : the energy is invariant under translations.
- `IsingModel.squareLattice_canonicalEnsemble_image_vadd_partitionFunction` : the partition
  function is invariant under translations.

## iii. Table of contents

- A. The model
- B. The energy of a region
- C. Translation invariance

## iv. References

* E. Ising, Beitrag zur Theorie des Ferromagnetismus, Z. Phys. 31 (1925), pp. 253–258, second
  section (the linear chain of spins with nearest-neighbour interaction) and third section (the
  extension of the model to higher-dimensional lattices).
  <https://doi.org/10.1007/BF02980577>. [ref: ising_1925]
* H. Duminil-Copin, Lectures on the Ising and Potts models on the hypercubic lattice,
  Section 1.1.1 (the Hamiltonian of a ferromagnetic nearest-neighbour spin model),
  <https://arxiv.org/pdf/1707.00520#page=3>. [ref: duminil_copin_ising_potts_2017]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open Crystal CanonicalEnsemble

/-! ## A. The model -/

/-- The Ising model with coupling constant `J` on the square lattice, with zero external field.
It is a ferromagnet when `J` is positive. -/
def squareLattice (J : ℝ) : IsingModel (bravais 2).Site where
  graph := (hypercubicGraph 2).toSimpleGraph
  coupling := J

variable (J : ℝ)

/-- The lattice of the model is the nearest-neighbour graph of the square lattice. -/
@[simp] lemma squareLattice_graph :
    (squareLattice J).graph = (hypercubicGraph 2).toSimpleGraph := rfl

/-- The coupling constant of the model is `J`. -/
@[simp] lemma squareLattice_coupling : (squareLattice J).coupling = J := rfl

/-- Every site of the square lattice has four nearest neighbours. -/
lemma squareLattice_degree (x : (bravais 2).Site) : (squareLattice J).graph.degree x = 4 :=
  hypercubicGraph_degree x

/-! ## B. The energy of a region -/

variable (Λ : Finset (bravais 2).Site) (σ τ : (bravais 2).Site → IsingSpin)

/-- A region of the square lattice has at most four bonds for each of its sites. -/
lemma card_squareLattice_bonds_le : ((squareLattice J).bonds Λ).card ≤ 4 * Λ.card := by
  rw [mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun x _ => ?_
  rw [SimpleGraph.card_incidenceFinset_eq_degree, squareLattice_degree]

/-- The magnitude of the energy of a region is at most four times the magnitude of the coupling
constant for each site of the region. -/
lemma abs_squareLattice_energy_le :
    |(squareLattice J).energy Λ σ| ≤ 4 * |J| * Λ.card := by
  refine ((squareLattice J).abs_energy_le Λ σ).trans ?_
  rw [squareLattice_coupling, mul_comm 4, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mod_cast card_squareLattice_bonds_le J Λ) (abs_nonneg J)

/-! ## C. Translation invariance -/

/-- The translation of the square lattice by the integer vector `a`, as a symmetry of the lattice
of the model. -/
def squareLatticeTranslation (a : Fin 2 → ℤ) :
    (squareLattice J).graph ≃g (squareLattice J).graph :=
  (hypercubicGraph 2).translateIso a

/-- The translation by `a` moves every site by `a`. -/
@[simp] lemma squareLatticeTranslation_apply (a : Fin 2 → ℤ) (x : (bravais 2).Site) :
    squareLatticeTranslation J a x = a +ᵥ x := rfl

/-- The energy of a region does not change when the region and the spins are translated together
by the integer vector `a`. -/
lemma squareLattice_energy_image_vadd (a : Fin 2 → ℤ) :
    (squareLattice J).energy (Λ.image (a +ᵥ ·)) σ =
      (squareLattice J).energy Λ fun x => σ (a +ᵥ x) :=
  (squareLattice J).energy_image Λ σ (squareLatticeTranslation J a)

/-- The partition function of a region does not change when the region and the boundary condition
are translated together by the integer vector `a`. -/
lemma squareLattice_canonicalEnsemble_image_vadd_partitionFunction (kB : BoltzmannConstant)
    (T : Temperature) (a : Fin 2 → ℤ) :
    ((squareLattice J).canonicalEnsemble (Λ.image (a +ᵥ ·)) τ).partitionFunction kB T =
      ((squareLattice J).canonicalEnsemble Λ fun x => τ (a +ᵥ x)).partitionFunction kB T :=
  canonicalEnsemble_image_partitionFunction Λ τ kB T (squareLatticeTranslation J a)

end IsingModel

end Physlib.CondensedMatter
