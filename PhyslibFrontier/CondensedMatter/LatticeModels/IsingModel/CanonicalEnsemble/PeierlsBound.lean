/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.BoundaryBonds
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.MinimalWallInteriors
/-!

# The finite-volume Peierls bound

## i. Overview

Consider a fixed set of sites inside a finite Ising system. The probability that every
bond crossing its boundary is broken is at most the Boltzmann factor for the energy cost
of this domain wall. For positive coupling and positive temperature this bound decays
exponentially with the number of crossing bonds. At zero temperature Physlib sets the
inverse temperature to zero, so the bound becomes trivial.

The estimate works with any fixed boundary condition. To apply it to the magnetisation
with plus boundary spins, one needs a family of possible domain walls such that at least
one occurs whenever a chosen spin points down. The last result separates this geometric
problem from the probability estimate.

## ii. Key results

- `IsingModel.canonicalEnsemble_probability_ite_neg` : Boltzmann factor for a domain wall.
- `IsingModel.peierls_bound` : probability bound for a prescribed domain wall.
- `IsingModel.peierls_bound_of_cover` : probability bound for an event covered by domain walls.

## iii. Table of contents

- A. Flipping the spins inside a domain wall
- B. Probability bounds

## iv. References

* R. Peierls, On Ising's model of ferromagnetism, Math. Proc. Camb. Philos. Soc. 32 (1936),
  pp. 477–481, <https://doi.org/10.1017/S0305004100019174> (the Boltzmann-factor bound on a
  domain wall in the Peierls argument). [ref: peierls_1936]
* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  Section 2.6, [equation (4)](https://arxiv.org/html/math/9905031#S2.E4)
  (finite-volume Gibbs distribution). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin CanonicalEnsemble

variable {V : Type} [DecidableEq V] {I : IsingModel V} {Λ A : Finset V}
  {τ : V → IsingSpin} (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. Flipping the spins inside a domain wall -/

/-- Removing a domain wall changes the finite-volume energy by twice the coupling constant
per crossing bond without changing the boundary condition. -/
lemma canonicalEnsemble_energy_sub_ite_neg {σ : Λ → IsingSpin} (hA : A ⊆ Λ)
    (h : I.boundaryBonds A ⊆ I.brokenBonds Λ (withBoundaryCondition σ τ)) :
    (I.canonicalEnsemble Λ τ).energy σ -
      (I.canonicalEnsemble Λ τ).energy (fun x => if x.val ∈ A then -σ x else σ x) =
        2 * I.coupling * (I.boundaryBonds A).card := by
  rw [canonicalEnsemble_energy, canonicalEnsemble_energy, ← energy_sub_energy_ite_neg hA h]
  congr 2
  funext x
  by_cases hx : x ∈ Λ
  · simp only [withBoundaryCondition_apply_of_mem _ _ hx]
  · have hxA : x ∉ A := fun ha => hx (hA ha)
    simp only [withBoundaryCondition_apply_of_notMem _ _ hx, ite_eq_right hxA]

/-- The relative probability of a configuration compared with the one obtained by removing
a domain wall is the Boltzmann factor for the wall energy.
At zero temperature Physlib sets the inverse temperature to zero. -/
lemma canonicalEnsemble_probability_ite_neg {σ : Λ → IsingSpin} (hA : A ⊆ Λ)
    (h : I.boundaryBonds A ⊆ I.brokenBonds Λ (withBoundaryCondition σ τ)) :
    (I.canonicalEnsemble Λ τ).probability kB T σ =
      Real.exp (-T.β kB * (2 * I.coupling * (I.boundaryBonds A).card)) *
        (I.canonicalEnsemble Λ τ).probability kB T
          (fun x => if x.val ∈ A then -σ x else σ x) := by
  rw [← canonicalEnsemble_energy_sub_ite_neg hA h, probability, probability, ← mul_div_assoc,
    ← Real.exp_add, ← mul_add, sub_add_cancel]

/-! ## B. Probability bounds -/

/-- The probability of a prescribed boundary consisting entirely of broken bonds is at most
the Boltzmann factor for its domain wall energy.
At zero temperature Physlib sets the inverse temperature to zero. -/
lemma peierls_bound (hA : A ⊆ Λ) (E : Finset (Λ → IsingSpin))
    (h : ∀ σ ∈ E, I.boundaryBonds A ⊆ I.brokenBonds Λ (withBoundaryCondition σ τ)) :
    ∑ σ ∈ E, (I.canonicalEnsemble Λ τ).probability kB T σ ≤
      Real.exp (-T.β kB * (2 * I.coupling * (I.boundaryBonds A).card)) := by
  let flip (σ : Λ → IsingSpin) (x : Λ) := if x.val ∈ A then -σ x else σ x
  have hinv : Function.Involutive flip := by
    intro σ
    funext x
    by_cases hx : x.val ∈ A <;> simp [flip, hx]
  let p := (I.canonicalEnsemble Λ τ).probability kB T
  have hp : ∑ σ ∈ E, p (flip σ) ≤ 1 := by
    rw [← Finset.sum_image hinv.injective.injOn]
    calc
      _ ≤ ∑ σ, p σ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun σ _ _ => ((I.canonicalEnsemble Λ τ).probability_pos kB T σ).le
      _ = 1 := sum_probability_eq_one kB _ T
  calc
    _ = Real.exp (-T.β kB * (2 * I.coupling * (I.boundaryBonds A).card)) *
        ∑ σ ∈ E, p (flip σ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ hσ => canonicalEnsemble_probability_ite_neg kB T hA (h σ hσ)
    _ ≤ _ := mul_le_of_le_one_right (Real.exp_pos _).le hp

/-- An event requiring at least one of a family of domain walls has probability at most
the sum of their Boltzmann factors.
At zero temperature Physlib sets the inverse temperature to zero. -/
lemma peierls_bound_of_cover (E : Finset (Λ → IsingSpin)) (F : Finset (Finset V))
    (hF : ∀ A ∈ F, A ⊆ Λ)
    (h : ∀ σ ∈ E, ∃ A ∈ F, I.boundaryBonds A ⊆ I.brokenBonds Λ (withBoundaryCondition σ τ)) :
    ∑ σ ∈ E, (I.canonicalEnsemble Λ τ).probability kB T σ ≤
      ∑ A ∈ F, Real.exp (-T.β kB * (2 * I.coupling * (I.boundaryBonds A).card)) := by
  let wall (A : Finset V) (σ : Λ → IsingSpin) :=
    I.boundaryBonds A ⊆ I.brokenBonds Λ (withBoundaryCondition σ τ)
  let p := (I.canonicalEnsemble Λ τ).probability kB T
  calc
    _ ≤ ∑ A ∈ F, ∑ σ ∈ E.filter (wall A), p σ := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun σ hσ => ?_
      obtain ⟨A, hA, ha⟩ := h σ hσ
      have hp : 0 ≤ p σ := ((I.canonicalEnsemble Λ τ).probability_pos kB T σ).le
      exact (ite_eq_left (show wall A σ from ha)).symm.le.trans
        (Finset.single_le_sum (f := fun B => if wall B σ then p σ else 0)
          (fun B _ => ite_nonneg hp le_rfl) hA)
    _ ≤ _ := Finset.sum_le_sum fun A hA => peierls_bound kB T (hF A hA) _
      fun _ hσ => (Finset.mem_filter.mp hσ).2

variable (I Λ) in
/-- With plus boundary spins the probability of a down spin is bounded by the sum of
Boltzmann factors of the minimal walls around the site.
At zero temperature Physlib sets the inverse temperature to zero. -/
lemma peierls_bound_down (x : V) :
    ∑ σ ∈ Finset.univ.filter (fun σ : Λ → IsingSpin =>
        withBoundaryCondition σ (fun _ => up) x = down),
      (I.canonicalEnsemble Λ (fun _ => up)).probability kB T σ ≤
    ∑ A ∈ I.minimalWallInteriors Λ x,
      Real.exp (-T.β kB * (2 * I.coupling * (I.boundaryBonds A).card)) :=
  peierls_bound_of_cover kB T _ _ (fun _ ha => (mem_minimalWallInteriors.mp ha).1)
    fun _ hσ => I.exists_mem_minimalWallInteriors_of_down (Finset.mem_filter.mp hσ).2

end Physlib.CondensedMatter.IsingModel
