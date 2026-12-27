/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
/-!

# The Ising model

## i. Overview

The Ising model describes a magnet as a lattice of spins, each pointing up or down. The sites of
the lattice are the vertices of a graph, and its edges, the bonds, join nearest neighbours. Only
the two spins of a bond interact, and there is no external magnetic field. A bond lowers the
energy by the coupling constant when its two spins are aligned. It raises the energy by the same
amount when they are opposite. For a positive coupling constant aligned spins are favoured, and
the model is a ferromagnet.

The lattice may be infinite, so the energy is defined for a finite region `Λ`. It is the sum of
the energies of the bonds with at least one site in `Λ`. This includes the bonds joining `Λ` to
its neighbours outside. The spins outside `Λ` therefore act as a boundary condition for the spins
inside.

Flipping every spin does not change the energy. This symmetry is broken spontaneously in the
ordered phase of the ferromagnet at low temperature.

In a ferromagnet, let two configurations exchange spins, so that one gets the smaller and the
other the larger of the two spins at each site. Their total energy does not increase. This is the
source of the correlation inequalities of the ferromagnet.

For nested regions `Λ ⊆ Λ'`, the bonds of `Λ'` that are not bonds of `Λ` have both ends outside
`Λ`. Changing only the spins inside `Λ` therefore changes the energy of `Λ'` as much as the energy
of `Λ`.

A symmetry of the lattice, such as a translation, maps bonds to bonds. The energy does not change
when such a symmetry is applied to the region and the spins together.

## ii. Key results

- `IsingModel` : a lattice of sites, given as a graph, with a coupling constant.
- `IsingModel.bondEnergy` : the energy of a bond in a spin configuration.
- `IsingModel.bonds` : the bonds with at least one site in a finite region.
- `IsingModel.energy` : the energy of a finite region in a spin configuration.
- `IsingModel.energy_neg` : flipping every spin does not change the energy.
- `IsingModel.energy_congr` : the energy of a region depends only on the spins in the region and
  on its neighbours.
- `IsingModel.energy_sub_energy_of_subset` : changing only the spins inside a region changes the
  energy of a larger region as much as the energy of the region itself.
- `IsingModel.energy_image` : a symmetry of the lattice, applied to the region and the spins
  together, does not change the energy.
- `IsingModel.energy_const_le` : in a ferromagnet, a configuration with all spins aligned has the
  lowest energy.
- `IsingModel.energy_inf_add_energy_sup_le` : in a ferromagnet, sorting the spins of two
  configurations at each site does not increase their total energy.

## iii. Table of contents

- A. The model
- B. The energy of a bond
- C. The bonds of a region
- D. The energy of a region
- E. Nested regions
- F. Symmetries of the lattice

## iv. References

* E. Ising, Beitrag zur Theorie des Ferromagnetismus, Z. Phys. 31 (1925), pp. 253–258, second
  section (the linear chain of spins with an interaction between neighbours) and third section
  (the lattice in three dimensions). <https://doi.org/10.1007/BF02980577>. [ref: ising_1925]
* H. Duminil-Copin, Lectures on the Ising and Potts models on the hypercubic lattice,
  Section 1.1.1 (the Hamiltonian of a ferromagnetic nearest-neighbour spin model, and the origin
  of the Ising model, credited to Lenz and to Ising),
  <https://arxiv.org/pdf/1707.00520#page=3>. [ref: duminil_copin_ising_potts_2017]
* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  Section 2.5 (the Hamiltonian of a finite region, summed over the neighbour pairs with at least
  one site in the region), <https://arxiv.org/pdf/math/9905031#page=8>.
  [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

/-! ## A. The model -/

/-- The Ising model with zero external field on a lattice with sites `V`. The spins of
neighbouring sites interact with the coupling constant `coupling`. Lenz introduced the model in
1920, and Ising (1925) solved it for a linear chain. -/
structure IsingModel (V : Type*) where
  /-- The graph of the lattice, whose edges join the nearest neighbours. -/
  graph : SimpleGraph V
  /-- Every site has finitely many neighbours. -/
  [locallyFinite : graph.LocallyFinite]
  /-- The coupling constant, the amount by which a bond lowers the energy when its two spins are
  aligned. It is positive for a ferromagnet. -/
  coupling : ℝ

attribute [instance] IsingModel.locallyFinite

namespace IsingModel

variable {V : Type*} (I : IsingModel V)

/-! ## B. The energy of a bond -/

/-- The energy of the bond `e` in the spin configuration `σ`. It is minus the coupling constant
when the spins at the two ends of the bond are aligned, and the coupling constant when they are
opposite. -/
noncomputable def bondEnergy (σ : V → IsingSpin) (e : Sym2 V) : ℝ :=
  Sym2.lift ⟨fun x y => -I.coupling * ((σ x).toReal * (σ y).toReal),
    fun _ _ => congrArg _ (mul_comm _ _)⟩ e

/-- The energy of the bond joining the sites `x` and `y` is minus the coupling constant times the
product of the values of the two spins. -/
@[simp] lemma bondEnergy_mk (σ : V → IsingSpin) (x y : V) :
    I.bondEnergy σ s(x, y) = -I.coupling * ((σ x).toReal * (σ y).toReal) := rfl

/-- Flipping every spin does not change the energy of a bond. -/
@[simp] lemma bondEnergy_neg (σ : V → IsingSpin) (e : Sym2 V) :
    I.bondEnergy (-σ) e = I.bondEnergy σ e := by
  induction e using Sym2.ind
  simp

/-- The energy of a bond has the magnitude of the coupling constant. -/
lemma abs_bondEnergy (σ : V → IsingSpin) (e : Sym2 V) :
    |I.bondEnergy σ e| = |I.coupling| := by
  induction e using Sym2.ind
  simp [abs_mul]

/-- When all spins are aligned, the energy of every bond is minus the coupling constant. -/
@[simp] lemma bondEnergy_const (s : IsingSpin) (e : Sym2 V) :
    I.bondEnergy (fun _ => s) e = -I.coupling := by
  induction e using Sym2.ind
  simp

variable {I} in
/-- For a non-negative coupling constant, as in a ferromagnet, the energy of a bond is lowest
when its two spins are aligned. -/
lemma neg_coupling_le_bondEnergy (hJ : 0 ≤ I.coupling) (σ : V → IsingSpin) (e : Sym2 V) :
    -I.coupling ≤ I.bondEnergy σ e := by
  induction e using Sym2.ind
  rw [bondEnergy_mk, neg_mul]
  exact neg_le_neg (mul_le_of_le_one_right hJ (IsingSpin.toReal_mul_toReal_le_one _ _))

variable {I} in
/-- For a non-negative coupling constant, as in a ferromagnet, sorting the spins of two
configurations does not increase the total energy of a bond in them. At each site, one configuration
gets the smaller spin and the other gets the larger spin. -/
lemma bondEnergy_inf_add_bondEnergy_sup_le (hJ : 0 ≤ I.coupling) (σ σ' : V → IsingSpin)
    (e : Sym2 V) :
    I.bondEnergy (σ ⊓ σ') e + I.bondEnergy (σ ⊔ σ') e ≤ I.bondEnergy σ e + I.bondEnergy σ' e := by
  induction e using Sym2.ind with
  | _ x y =>
    have h (s t s' t' : IsingSpin) : s.toReal * t.toReal + s'.toReal * t'.toReal ≤
        (s ⊓ s').toReal * (t ⊓ t').toReal + (s ⊔ s').toReal * (t ⊔ t').toReal := by
      cases s <;> cases s' <;> cases t <;> cases t' <;> norm_num
    simp only [bondEnergy_mk, ← mul_add, Pi.inf_apply, Pi.sup_apply]
    exact mul_le_mul_of_nonpos_left (h _ _ _ _) (neg_nonpos.2 hJ)

/-! ## C. The bonds of a region -/

section Region

variable [DecidableEq V] (Λ Λ' : Finset V)

/-- The bonds of the finite region `Λ`, the pairs of nearest neighbours with at least one site in
`Λ`. They include the bonds joining `Λ` to its neighbours outside. -/
def bonds : Finset (Sym2 V) := Λ.biUnion fun x => I.graph.incidenceFinset x

variable {I Λ Λ'}

/-- A bond of a region is an edge of the lattice with at least one end in the region. -/
lemma mem_bonds {e : Sym2 V} : e ∈ I.bonds Λ ↔ e ∈ I.graph.edgeSet ∧ ∃ x ∈ Λ, x ∈ e := by
  simp only [bonds, Finset.mem_biUnion, SimpleGraph.mem_incidenceFinset, SimpleGraph.incidenceSet,
    Set.mem_ofPred_eq]
  exact ⟨fun ⟨x, hx, he, hxe⟩ => ⟨he, x, hx, hxe⟩, fun ⟨he, x, hx, hxe⟩ => ⟨x, hx, he, hxe⟩⟩

/-- The sites `x` and `y` form a bond of a region when they are nearest neighbours and one of
them is in the region. -/
lemma mk_mem_bonds {x y : V} : s(x, y) ∈ I.bonds Λ ↔ I.graph.Adj x y ∧ (x ∈ Λ ∨ y ∈ Λ) := by
  rw [mem_bonds, SimpleGraph.mem_edgeSet]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨z, hz, hze⟩
    rcases Sym2.mem_iff.1 hze with rfl | rfl
    exacts [Or.inl hz, Or.inr hz]
  · rintro (h | h)
    exacts [⟨x, h, Sym2.mem_mk_left x y⟩, ⟨y, h, Sym2.mem_mk_right x y⟩]

variable (I) in
/-- The empty region has no bonds. -/
@[simp] lemma bonds_empty : I.bonds ∅ = ∅ := rfl

/-- A larger region has more bonds. -/
lemma bonds_mono (h : Λ ⊆ Λ') : I.bonds Λ ⊆ I.bonds Λ' :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

/-- A bond of a region `Λ'` that is not a bond of a region `Λ` has both ends outside `Λ`. -/
lemma notMem_of_mem_bonds_sdiff {e : Sym2 V} (he : e ∈ I.bonds Λ' \ I.bonds Λ) {x : V}
    (hx : x ∈ e) : x ∉ Λ := fun hxΛ =>
  (Finset.mem_sdiff.1 he).2 (mem_bonds.2 ⟨(mem_bonds.1 (Finset.mem_sdiff.1 he).1).1, x, hxΛ, hx⟩)

/-! ## D. The energy of a region -/

variable (I Λ) (σ σ' : V → IsingSpin)

/-- The energy of the finite region `Λ` in the spin configuration `σ`, the sum of the energies of
the bonds of `Λ`. The spins outside `Λ` act as a boundary condition. -/
noncomputable def energy : ℝ := ∑ e ∈ I.bonds Λ, I.bondEnergy σ e

/-- The energy of a region is the sum of the energies of its bonds. -/
lemma energy_eq_sum : I.energy Λ σ = ∑ e ∈ I.bonds Λ, I.bondEnergy σ e := rfl

/-- The energy of a single site `x` is minus the coupling constant times the value of its spin
times the sum of the values of the neighbouring spins. -/
lemma energy_singleton (x : V) : I.energy {x} σ =
    -I.coupling * (σ x).toReal * ∑ y ∈ I.graph.neighborFinset x, (σ y).toReal := by
  have h : I.bonds {x} = (I.graph.neighborFinset x).image fun y => s(x, y) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mk_mem_bonds, Finset.mem_singleton, Finset.mem_image,
        SimpleGraph.mem_neighborFinset, Sym2.eq_iff]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        exacts [⟨b, hab, Or.inl ⟨rfl, rfl⟩⟩, ⟨a, hab.symm, Or.inr ⟨rfl, rfl⟩⟩]
      · rintro ⟨y, hy, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        exacts [⟨hy, Or.inl rfl⟩, ⟨hy.symm, Or.inr rfl⟩]
  rw [energy_eq_sum, h, Finset.sum_image fun _ _ _ _ => Sym2.congr_right.1, Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [bondEnergy_mk, mul_assoc]

/-- The empty region has zero energy. -/
@[simp] lemma energy_empty : I.energy ∅ σ = 0 := by
  simp [energy]

/-- Flipping every spin does not change the energy of a region. -/
@[simp] lemma energy_neg : I.energy Λ (-σ) = I.energy Λ σ := by
  simp [energy]

variable {σ σ'} in
/-- The energy of a region depends only on the spins in the region and on its neighbours. -/
lemma energy_congr (hΛ : ∀ x ∈ Λ, σ x = σ' x)
    (hN : ∀ x ∈ Λ, ∀ y, I.graph.Adj x y → σ y = σ' y) : I.energy Λ σ = I.energy Λ σ' := by
  refine Finset.sum_congr rfl fun e => ?_
  induction e using Sym2.ind with
  | _ x y =>
    intro he
    obtain ⟨hxy, hx | hy⟩ := mk_mem_bonds.1 he
    · rw [bondEnergy_mk, bondEnergy_mk, hΛ x hx, hN x hx y hxy]
    · rw [bondEnergy_mk, bondEnergy_mk, hΛ y hy, hN y hy x hxy.symm]

/-- The magnitude of the energy of a region is at most the magnitude of the coupling constant
times the number of its bonds. -/
lemma abs_energy_le : |I.energy Λ σ| ≤ |I.coupling| * (I.bonds Λ).card := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  simp [abs_bondEnergy, mul_comm]

/-- When all spins are aligned, the energy of a region is minus the coupling constant times the
number of its bonds. -/
lemma energy_const (s : IsingSpin) :
    I.energy Λ (fun _ => s) = -I.coupling * (I.bonds Λ).card := by
  simp [energy, mul_comm]

variable {I} in
/-- For a non-negative coupling constant, as in a ferromagnet, a configuration with all spins
aligned has the lowest energy in every region. -/
lemma energy_const_le (hJ : 0 ≤ I.coupling) (s : IsingSpin) :
    I.energy Λ (fun _ => s) ≤ I.energy Λ σ :=
  Finset.sum_le_sum fun e _ => by
    rw [bondEnergy_const]
    exact neg_coupling_le_bondEnergy hJ σ e

variable {I} in
/-- For a non-negative coupling constant, as in a ferromagnet, sorting the spins of two
configurations does not increase their total energy in a region. At each site, one configuration
gets the smaller spin and the other gets the larger spin. -/
lemma energy_inf_add_energy_sup_le (hJ : 0 ≤ I.coupling) :
    I.energy Λ (σ ⊓ σ') + I.energy Λ (σ ⊔ σ') ≤ I.energy Λ σ + I.energy Λ σ' := by
  simp only [energy_eq_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun e _ => bondEnergy_inf_add_bondEnergy_sup_le hJ σ σ' e

/-! ## E. Nested regions -/

variable {Λ} in
/-- The energy of a larger region is the energy of a smaller region inside it plus the energies
of the bonds of the larger region that do not touch the smaller one. -/
lemma energy_eq_energy_add_sum_sdiff (h : Λ ⊆ Λ') :
    I.energy Λ' σ = I.energy Λ σ + ∑ e ∈ I.bonds Λ' \ I.bonds Λ, I.bondEnergy σ e := by
  rw [energy, energy, ← Finset.sum_sdiff (bonds_mono (I := I) h), add_comm]

variable {Λ σ σ'} in
/-- When only the spins inside a region `Λ` change, the energy of a larger region `Λ'` changes by
as much as the energy of `Λ`. -/
lemma energy_sub_energy_of_subset (h : Λ ⊆ Λ') (hσ : ∀ x ∉ Λ, σ x = σ' x) :
    I.energy Λ' σ - I.energy Λ' σ' = I.energy Λ σ - I.energy Λ σ' := by
  have hbonds : ∑ e ∈ I.bonds Λ' \ I.bonds Λ, I.bondEnergy σ e =
      ∑ e ∈ I.bonds Λ' \ I.bonds Λ, I.bondEnergy σ' e := by
    refine Finset.sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ x y =>
      rw [bondEnergy_mk, bondEnergy_mk,
        hσ x (notMem_of_mem_bonds_sdiff he (Sym2.mem_mk_left x y)),
        hσ y (notMem_of_mem_bonds_sdiff he (Sym2.mem_mk_right x y))]
  rw [I.energy_eq_energy_add_sum_sdiff σ h, I.energy_eq_energy_add_sum_sdiff σ' h, hbonds,
    add_sub_add_right_eq_sub]

/-! ## F. Symmetries of the lattice -/

variable (φ : I.graph ≃g I.graph)

/-- A symmetry `φ` of the lattice maps the bonds of a region to the bonds of the image of the
region. -/
lemma bonds_image : I.bonds (Λ.image φ) = (I.bonds Λ).image (Sym2.map φ) := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    obtain ⟨x, rfl⟩ := φ.surjective x
    obtain ⟨y, rfl⟩ := φ.surjective y
    rw [← Sym2.map_mk, (Sym2.map.injective φ.injective).mem_finset_image, Sym2.map_mk,
      mk_mem_bonds, mk_mem_bonds, φ.map_adj_iff, φ.injective.mem_finset_image,
      φ.injective.mem_finset_image]

/-- The energy of the image of a region under a symmetry `φ` of the lattice is the energy of the
region itself, with each site `x` carrying the spin at `φ x`. -/
lemma energy_image : I.energy (Λ.image φ) σ = I.energy Λ (σ ∘ φ) := by
  rw [energy, bonds_image, Finset.sum_image (Sym2.map.injective φ.injective).injOn]
  refine Finset.sum_congr rfl fun e _ => ?_
  induction e using Sym2.ind
  simp

end Region

end IsingModel

end Physlib.CondensedMatter
