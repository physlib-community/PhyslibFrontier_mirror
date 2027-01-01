/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.MinimalWallInteriors
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.Basic
import Mathlib.Analysis.SpecificLimits.Normed
/-!

# Exponential counts of minimal Ising walls

## i. Overview

A wall costs energy proportional to its perimeter. An exponential bound on the
number of interiors at each perimeter lets us sum their Boltzmann factors when
the energy cost per bond outweighs the growth in the number of walls.

## ii. Key results

- `IsingModel.HasWallCountBound` : exponential upper bound by perimeter.
- `IsingModel.sum_minimalWallInteriors_le_of_hasWallCountBound` : geometric series estimate.

## iii. Table of contents

- A. Perimeter counts
- B. Sum of Boltzmann factors

## iv. References

* R. Peierls, On Ising's model of ferromagnetism, Math. Proc. Camb. Philos. Soc. 32 (1936),
  pp. 477–481, <https://doi.org/10.1017/S0305004100019174> (the argument that sums the
  Boltzmann weights of domain walls, using an exponential bound on their number).
  [ref: peierls_1936]
* R. B. Griffiths, Peierls proof of spontaneous magnetization in a two-dimensional Ising
  ferromagnet, Phys. Rev. 136 (1964), A437,
  <https://doi.org/10.1103/PhysRev.136.A437> (a rigorous form of the Peierls argument).
  [ref: griffiths_1964]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

variable {V : Type*} [DecidableEq V]

/-! ## A. Perimeter counts -/

/-- Every minimal wall around the site `x` in volume `Λ` has positive perimeter.
The exponential growth factor `C` bounds the number of possible interiors of perimeter `n`
by `C ^ n`. -/
def HasWallCountBound (I : IsingModel V) (Λ : Finset V) (x : V) (C : ℝ) : Prop :=
  (∀ A ∈ I.minimalWallInteriors Λ x, (I.boundaryBonds A).Nonempty) ∧
    ∀ n : ℕ, (((I.minimalWallInteriors Λ x).filter fun A =>
      (I.boundaryBonds A).card = n).card : ℝ) ≤ C ^ n

/-! ## B. Sum of Boltzmann factors -/

variable {I : IsingModel V} {Λ : Finset V} {x : V} {C : ℝ}
  (kB : BoltzmannConstant) (T : Temperature)

/-- A geometric series bounds the total Boltzmann weight of minimal walls around a site
when the wall-count growth factor times the Boltzmann factor per broken bond is less than one. -/
lemma sum_minimalWallInteriors_le_of_hasWallCountBound
    (hwalls : I.HasWallCountBound Λ x C)
    (hC : 0 ≤ C) (hr : C * Real.exp (-T.β kB * (2 * I.coupling)) < 1) :
    ∑ A ∈ I.minimalWallInteriors Λ x,
      Real.exp (-T.β kB * (2 * I.coupling * (I.boundaryBonds A).card)) ≤
    (1 - C * Real.exp (-T.β kB * (2 * I.coupling)))⁻¹ - 1 := by
  let F := I.minimalWallInteriors Λ x
  let p := fun A => (I.boundaryBonds A).card
  let S := F.image p
  let w := Real.exp (-T.β kB * (2 * I.coupling))
  have hw : 0 ≤ w := (Real.exp_pos _).le
  have hzero : 0 ∉ S := by
    intro h
    obtain ⟨A, ha, he⟩ := Finset.mem_image.mp h
    exact (Finset.card_pos.mpr (hwalls.1 A ha)).ne' he
  have hs := hasSum_geometric_of_lt_one (mul_nonneg hC hw) hr
  calc
    _ = ∑ A ∈ F, w ^ p A := by
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [← Real.exp_natCast_mul]
      congr 1
      dsimp [p]
      ring
    _ = ∑ n ∈ S, ∑ A ∈ F.filter (fun A => p A = n), w ^ p A :=
      (Finset.sum_fiberwise_of_maps_to (fun _ => Finset.mem_image_of_mem p) _).symm
    _ ≤ ∑ n ∈ S, (C * w) ^ n := by
      refine Finset.sum_le_sum fun n _ => ?_
      rw [mul_pow]
      calc
        _ = ∑ _A ∈ F.filter (fun A => p A = n), w ^ n :=
          Finset.sum_congr rfl fun _ ha => congrArg (w ^ ·) (Finset.mem_filter.mp ha).2
        _ ≤ _ := by
          rw [Finset.sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hwalls.2 n) (pow_nonneg hw n)
    _ ≤ _ := by
      have hb := hs.summable.sum_le_tsum (insert 0 S)
        (fun n _ => pow_nonneg (mul_nonneg hC hw) n)
      rw [Finset.sum_insert hzero, pow_zero, hs.tsum_eq, add_comm] at hb
      exact le_sub_iff_add_le.mpr hb

end Physlib.CondensedMatter.IsingModel
