/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.WithBoundaryCondition
public import Physlib.StatisticalMechanics.CanonicalEnsemble.Finite
/-!

# The canonical ensemble of a finite region of the Ising model

## i. Overview

The spins of a finite region `Λ` of the lattice are in thermal equilibrium with a heat bath,
while the spins outside `Λ` are held fixed. The fixed spins are the boundary condition `τ`. The
microstates are the spin configurations `σ` of `Λ`. The energy of a microstate is the energy of
`Λ` in the configuration of the whole lattice that agrees with `σ` inside `Λ` and with `τ`
outside. The probabilities of the microstates form the finite-volume Gibbs distribution with
boundary condition `τ`.

This is a finite canonical ensemble of Physlib. Its partition function, probabilities, mean
energy and entropy are therefore those of `CanonicalEnsemble`. In particular every configuration
has a positive probability, and the probabilities sum to one.

Only the boundary spins next to `Λ` matter. The Gibbs distributions of nested regions `Λ ⊆ Λ'`
are consistent. Fix the spins of `Λ'` outside `Λ`. Then the spins of `Λ` follow the Gibbs
distribution of `Λ`, with the fixed spins as part of its boundary condition. This is the
finite-volume form of the Dobrushin–Lanford–Ruelle (DLR) condition. That condition defines the
Gibbs measures of the infinite lattice.

Flipping the boundary condition and every spin of `Λ` together changes nothing. In a ferromagnet
whose boundary spins all point the same way, the configuration in which every spin of `Λ` points
that way too is the most probable. Now take two ordered boundary conditions and a configuration of
`Λ` for each. Sorting the spins of the two configurations at each site does not lower the product
of their probabilities. The Fortuin–Kasteleyn–Ginibre (FKG) inequality follows from this.

A symmetry of the lattice maps a region to another region of the same shape. The two regions have
the same thermodynamics when the boundary condition is carried along by the symmetry.

## ii. Key results

- `IsingModel.canonicalEnsemble` : the canonical ensemble of a finite region with a boundary
  condition.
- `IsingModel.canonicalEnsemble_partitionFunction` : the partition function is the sum of the
  Boltzmann factors of the configurations of the region.
- `IsingModel.canonicalEnsemble_congr` : the ensemble depends only on the boundary spins that are
  neighbours of the region.
- `IsingModel.canonicalEnsemble_probability_of_subset` : the Gibbs distributions of nested
  regions are consistent.
- `IsingModel.canonicalEnsemble_neg` : flipping the boundary condition gives the same ensemble
  with every spin of the region flipped.
- `IsingModel.canonicalEnsemble_image` : a symmetry of the lattice maps the ensemble of a region
  to the ensemble of the image of the region.
- `IsingModel.canonicalEnsemble_probability_le_const` : in a ferromagnet whose boundary spins all
  point the same way, the configuration with every spin pointing that way is the most probable.
- `IsingModel.canonicalEnsemble_probability_mul_le_inf_mul_sup` : in a ferromagnet, sorting the
  spins of two configurations at each site does not lower the product of their probabilities.

## iii. Table of contents

- A. The canonical ensemble of a region
- B. Dependence on the boundary condition
- C. Nested regions
- D. The spin flip
- E. Ferromagnets
- F. Symmetries of the lattice

## iv. References

* Wikipedia contributors, Gibbs measure, section "Formal definition on lattices" (the Hamiltonian
  and the partition function of a finite region with boundary conditions, with the Ising model
  as the example, and the Dobrushin–Lanford–Ruelle equation),
  <https://en.wikipedia.org/wiki/Gibbs_measure#Formal_definition_on_lattices>.
  [ref: wikipedia_gibbs_measure]
* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases, Section 2.6,
  Definition 2.1 with [equation (3)](https://arxiv.org/html/math/9905031#S2.E3) (the DLR condition,
  credited to Dobrushin and to Lanford and Ruelle),
  [equation (4)](https://arxiv.org/html/math/9905031#S2.E4) (the finite-volume Gibbs distribution)
  and the text after [equation (5)](https://arxiv.org/html/math/9905031#S2.E5) (the compatibility
  of the distributions of nested regions). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open MeasureTheory CanonicalEnsemble IsingSpin

variable {V : Type} [DecidableEq V] (I : IsingModel V) (Λ : Finset V) (τ τ' : V → IsingSpin)
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The canonical ensemble of a region -/

/-- The canonical ensemble of the spins in the finite region `Λ`, with the spins outside `Λ` held
fixed at the boundary condition `τ`. A microstate is a spin configuration `σ` of `Λ`. Its energy
is the energy of `Λ` in the configuration of the whole lattice that agrees with `σ` inside `Λ`
and with `τ` outside. Its probabilities are the finite-volume Gibbs distribution of
Georgii–Häggström–Maes, Section 2.6, equation (4). -/
noncomputable def canonicalEnsemble : CanonicalEnsemble (Λ → IsingSpin) where
  energy σ := I.energy Λ (withBoundaryCondition σ τ)
  dof := 0
  μ := Measure.count
  energy_measurable := .of_discrete

/-- The energy of the configuration `σ` of a region is the energy of the region when the whole
lattice has the spins of `σ` inside the region and those of the boundary condition `τ` outside. -/
@[simp] lemma canonicalEnsemble_energy (σ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ τ).energy σ = I.energy Λ (withBoundaryCondition σ τ) := rfl

/-- A finite region has finitely many spin configurations, and each is counted once. -/
instance : IsFinite (I.canonicalEnsemble Λ τ) where
  μ_eq_count := rfl
  dof_eq_zero := rfl
  phase_space_unit_eq_one := rfl

/-- The partition function of a region with a boundary condition is the sum of the Boltzmann
factors of the spin configurations of the region. -/
lemma canonicalEnsemble_partitionFunction :
    (I.canonicalEnsemble Λ τ).partitionFunction kB T =
      ∑ σ : Λ → IsingSpin, Real.exp (-T.β kB * I.energy Λ (withBoundaryCondition σ τ)) :=
  partitionFunction_of_fintype kB _ T

/-- The probability of a spin configuration `σ` of a region is its Boltzmann factor divided by the
partition function. -/
lemma canonicalEnsemble_probability (σ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ τ).probability kB T σ =
      Real.exp (-T.β kB * I.energy Λ (withBoundaryCondition σ τ)) /
        (I.canonicalEnsemble Λ τ).mathematicalPartitionFunction kB T := rfl

/-! ## B. Dependence on the boundary condition -/

variable {I Λ τ τ'} in
/-- The canonical ensemble of a region depends only on the boundary spins that are neighbours of
the region. -/
lemma canonicalEnsemble_congr (h : ∀ x ∈ Λ, ∀ y ∉ Λ, I.graph.Adj x y → τ y = τ' y) :
    I.canonicalEnsemble Λ τ = I.canonicalEnsemble Λ τ' := by
  refine CanonicalEnsemble.ext (funext fun σ => ?_) rfl rfl rfl
  have hin (x : V) (hx : x ∈ Λ) : withBoundaryCondition σ τ x = withBoundaryCondition σ τ' x := by
    rw [withBoundaryCondition_apply_of_mem σ τ hx, withBoundaryCondition_apply_of_mem σ τ' hx]
  refine I.energy_congr Λ hin fun x hx y hxy => ?_
  by_cases hy : y ∈ Λ
  · exact hin y hy
  · rw [withBoundaryCondition_apply_of_notMem σ τ hy, withBoundaryCondition_apply_of_notMem σ τ' hy,
      h x hx y hy hxy]

/-- Replacing the spins of the boundary condition inside the region by `ρ` does not change the
canonical ensemble of the region. -/
@[simp] lemma canonicalEnsemble_withBoundaryCondition (ρ : Λ → IsingSpin) :
    I.canonicalEnsemble Λ (withBoundaryCondition ρ τ) = I.canonicalEnsemble Λ τ :=
  canonicalEnsemble_congr fun _ _ _ hy _ => withBoundaryCondition_apply_of_notMem ρ τ hy

/-! ## C. Nested regions -/

variable {Λ Λ'} in
/-- For nested regions `Λ ⊆ Λ'`, changing a configuration `σ` of `Λ'` only inside `Λ` into the
spins `ρ` changes the energy of `Λ'` as much as the energy of `Λ`. The boundary condition of `Λ'`
is `τ`. The boundary condition of `Λ` is `σ` in `Λ'` and `τ` outside `Λ'`. -/
lemma canonicalEnsemble_energy_sub_of_subset (h : Λ ⊆ Λ') (σ : Λ' → IsingSpin)
    (ρ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ' τ).energy
        (fun x => withBoundaryCondition ρ (withBoundaryCondition σ τ) x) -
      (I.canonicalEnsemble Λ' τ).energy σ =
    (I.canonicalEnsemble Λ (withBoundaryCondition σ τ)).energy ρ -
      (I.canonicalEnsemble Λ (withBoundaryCondition σ τ)).energy fun x => σ ⟨x, h x.2⟩ := by
  rw [canonicalEnsemble_energy, canonicalEnsemble_energy, canonicalEnsemble_energy,
    canonicalEnsemble_energy, withBoundaryCondition_of_subset h,
    ← withBoundaryCondition_restrict_of_subset h, withBoundaryCondition_restrict]
  exact I.energy_sub_energy_of_subset h fun y hy => withBoundaryCondition_apply_of_notMem ρ _ hy

variable {Λ Λ'} in
/-- The Gibbs distributions of nested regions `Λ ⊆ Λ'` are consistent. Let the boundary condition
of `Λ'` be `τ`. The probability of a configuration `σ` of `Λ'` is the probability that the spins
of `Λ'` outside `Λ` are those of `σ`, times the probability of the spins of `σ` in `Λ`. This
second probability is in the Gibbs distribution of `Λ` whose boundary condition is `σ` in `Λ'` and
`τ` outside `Λ'`. This is the compatibility condition of Georgii–Häggström–Maes, Section 2.6. -/
lemma canonicalEnsemble_probability_of_subset (h : Λ ⊆ Λ') (σ : Λ' → IsingSpin) :
    (I.canonicalEnsemble Λ' τ).probability kB T σ =
      (∑ ρ : Λ → IsingSpin, (I.canonicalEnsemble Λ' τ).probability kB T
        fun x => withBoundaryCondition ρ (withBoundaryCondition σ τ) x) *
      (I.canonicalEnsemble Λ (withBoundaryCondition σ τ)).probability kB T
        fun x => σ ⟨x, h x.2⟩ := by
  set 𝓒 := I.canonicalEnsemble Λ (withBoundaryCondition σ τ)
  set E₀ := (I.canonicalEnsemble Λ' τ).energy σ - 𝓒.energy fun x => σ ⟨x, h x.2⟩
  have hE (ρ : Λ → IsingSpin) : (I.canonicalEnsemble Λ' τ).energy
      (fun x => withBoundaryCondition ρ (withBoundaryCondition σ τ) x) = E₀ + 𝓒.energy ρ := by
    have := I.canonicalEnsemble_energy_sub_of_subset τ h σ ρ
    linarith
  have hσ : (I.canonicalEnsemble Λ' τ).energy σ = E₀ + 𝓒.energy fun x => σ ⟨x, h x.2⟩ := by
    simp [E₀]
  have hZ : 0 < 𝓒.mathematicalPartitionFunction kB T :=
    mathematicalPartitionFunction_pos_finite kB _ T
  simp only [probability, hE, hσ, ← Finset.sum_div, mul_add, Real.exp_add, ← Finset.mul_sum]
  rw [← mathematicalPartitionFunction_of_fintype, div_mul_div_comm,
    mul_right_comm _ (𝓒.mathematicalPartitionFunction kB T), mul_div_mul_right _ _ hZ.ne']

/-! ## D. The spin flip -/

/-- Flipping the boundary condition gives the same canonical ensemble with every spin of the
region flipped. -/
lemma canonicalEnsemble_neg : I.canonicalEnsemble Λ (-τ) =
    (I.canonicalEnsemble Λ τ).congr (MeasurableEquiv.neg (Λ → IsingSpin)) := by
  have hfinite :
      IsFinite ((I.canonicalEnsemble Λ τ).congr (MeasurableEquiv.neg (Λ → IsingSpin))) :=
    inferInstance
  refine CanonicalEnsemble.ext (funext fun σ => ?_) rfl rfl hfinite.μ_eq_count.symm
  rw [energy_congr_apply, canonicalEnsemble_energy, canonicalEnsemble_energy,
    MeasurableEquiv.neg_apply, ← I.energy_neg, ← withBoundaryCondition_neg, neg_neg]

/-- The energy of a configuration of a region does not change when the boundary condition and
every spin of the region are flipped together. -/
lemma canonicalEnsemble_neg_energy (σ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ (-τ)).energy (-σ) = (I.canonicalEnsemble Λ τ).energy σ := by
  rw [canonicalEnsemble_energy, canonicalEnsemble_energy, withBoundaryCondition_neg, energy_neg]

/-- Flipping the boundary condition does not change the partition function of a region. -/
lemma canonicalEnsemble_neg_partitionFunction :
    (I.canonicalEnsemble Λ (-τ)).partitionFunction kB T =
      (I.canonicalEnsemble Λ τ).partitionFunction kB T := by
  rw [canonicalEnsemble_neg, partitionFunction_congr]

/-- The probability of a configuration of a region does not change when the boundary condition
and every spin of the region are flipped together. -/
lemma canonicalEnsemble_neg_probability (σ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ (-τ)).probability kB T (-σ) =
      (I.canonicalEnsemble Λ τ).probability kB T σ := by
  rw [canonicalEnsemble_neg, probability_congr, MeasurableEquiv.neg_apply, neg_neg]

/-- Flipping the boundary condition changes the Gibbs distribution of a region into its image
under the flip of every spin of the region. -/
lemma canonicalEnsemble_neg_μProd :
    (I.canonicalEnsemble Λ (-τ)).μProd kB T =
      ((I.canonicalEnsemble Λ τ).μProd kB T).map Neg.neg := by
  rw [canonicalEnsemble_neg, μProd_congr, MeasurableEquiv.symm_neg, MeasurableEquiv.neg_apply]

/-! ## E. Ferromagnets -/

/-- When every boundary spin and every spin of a region is equal to `s`, the energy is minus the
coupling constant times the number of bonds of the region. -/
lemma canonicalEnsemble_energy_const (s : IsingSpin) :
    (I.canonicalEnsemble Λ fun _ => s).energy (fun _ => s) = -I.coupling * (I.bonds Λ).card := by
  rw [canonicalEnsemble_energy, withBoundaryCondition_const, energy_const]

variable {I} in
/-- In a ferromagnet whose boundary spins all equal `s`, the configuration with every spin of the
region equal to `s` has the lowest energy. -/
lemma canonicalEnsemble_energy_const_le (hJ : 0 ≤ I.coupling) (s : IsingSpin)
    (σ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ fun _ => s).energy (fun _ => s) ≤
      (I.canonicalEnsemble Λ fun _ => s).energy σ := by
  rw [canonicalEnsemble_energy_const, ← I.energy_const Λ s]
  exact energy_const_le Λ _ hJ s

variable {I} in
/-- In a ferromagnet whose boundary spins all equal `s`, the configuration with every spin of the
region equal to `s` is the most probable at every temperature. -/
lemma canonicalEnsemble_probability_le_const (hJ : 0 ≤ I.coupling) (s : IsingSpin)
    (σ : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ fun _ => s).probability kB T σ ≤
      (I.canonicalEnsemble Λ fun _ => s).probability kB T (fun _ => s) :=
  div_le_div_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
    (canonicalEnsemble_energy_const_le Λ hJ s σ) (neg_nonpos.2 (T.β kB).coe_nonneg)))
    (mathematicalPartitionFunction_nonneg kB _ T)

variable {I τ τ'} in
/-- Take a ferromagnet with boundary conditions `τ ≤ τ'` and a configuration of the region for each.
Moving the lower spin at each site to the configuration for `τ`, and the higher spin to the one for
`τ'`, does not lower the product of their probabilities. -/
lemma canonicalEnsemble_probability_mul_le_inf_mul_sup (hJ : 0 ≤ I.coupling) (hτ : τ ≤ τ')
    (σ σ' : Λ → IsingSpin) :
    (I.canonicalEnsemble Λ τ).probability kB T σ *
        (I.canonicalEnsemble Λ τ').probability kB T σ' ≤
      (I.canonicalEnsemble Λ τ).probability kB T (σ ⊓ σ') *
        (I.canonicalEnsemble Λ τ').probability kB T (σ ⊔ σ') := by
  simp only [canonicalEnsemble_probability, div_mul_div_comm, ← Real.exp_add, ← mul_add]
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ?_
    (neg_nonpos.2 (T.β kB).coe_nonneg))) (mul_nonneg (mathematicalPartitionFunction_nonneg kB _ T)
      (mathematicalPartitionFunction_nonneg kB _ T))
  have h := energy_inf_add_energy_sup_le Λ (withBoundaryCondition σ τ)
    (withBoundaryCondition σ' τ') hJ
  rwa [← withBoundaryCondition_inf, ← withBoundaryCondition_sup, inf_eq_left.2 hτ,
    sup_eq_right.2 hτ] at h

/-! ## F. Symmetries of the lattice -/

variable {I} (φ : I.graph ≃g I.graph)

/-- A symmetry `φ` of the lattice relates the spin configurations of a region to those of its
image. A configuration of the image gives the site `x` of the region the spin at `φ x`. -/
def configurationEquiv : (Λ.image φ → IsingSpin) ≃ᵐ (Λ → IsingSpin) :=
  .arrowCongr' (φ.toEquiv.subtypeEquiv fun _ => φ.injective.mem_finset_image.symm).symm (.refl _)

/-- The configuration of a region obtained from a configuration `σ` of its image under a symmetry
`φ` of the lattice has at the site `x` the spin of `σ` at `φ x`. -/
@[simp] lemma configurationEquiv_apply (σ : Λ.image φ → IsingSpin) (x : Λ) :
    configurationEquiv Λ φ σ x = σ ⟨φ x, Finset.mem_image_of_mem φ x.2⟩ := rfl

/-- The canonical ensemble of the image of a region under a symmetry `φ` of the lattice is the
canonical ensemble of the region itself, with the boundary spins and the spins of the region
carried along by `φ`. -/
lemma canonicalEnsemble_image : I.canonicalEnsemble (Λ.image φ) τ =
    (I.canonicalEnsemble Λ (τ ∘ φ)).congr (configurationEquiv Λ φ) := by
  have hfinite : IsFinite ((I.canonicalEnsemble Λ (τ ∘ φ)).congr (configurationEquiv Λ φ)) :=
    inferInstance
  refine CanonicalEnsemble.ext (funext fun σ => ?_) rfl rfl hfinite.μ_eq_count.symm
  rw [energy_congr_apply, canonicalEnsemble_energy, canonicalEnsemble_energy, energy_image]
  exact congrArg _ (withBoundaryCondition_comp φ.injective Λ σ τ)

/-- The partition function of a region does not change when a symmetry `φ` of the lattice is
applied to the region and the boundary condition together. -/
lemma canonicalEnsemble_image_partitionFunction :
    (I.canonicalEnsemble (Λ.image φ) τ).partitionFunction kB T =
      (I.canonicalEnsemble Λ (τ ∘ φ)).partitionFunction kB T := by
  rw [canonicalEnsemble_image, partitionFunction_congr]

/-- The probability of a configuration `σ` of the image of a region under a symmetry `φ` of the
lattice is the probability of the corresponding configuration of the region itself. -/
lemma canonicalEnsemble_image_probability (σ : Λ.image φ → IsingSpin) :
    (I.canonicalEnsemble (Λ.image φ) τ).probability kB T σ =
      (I.canonicalEnsemble Λ (τ ∘ φ)).probability kB T (configurationEquiv Λ φ σ) := by
  rw [canonicalEnsemble_image, probability_congr]

end IsingModel

end Physlib.CondensedMatter
