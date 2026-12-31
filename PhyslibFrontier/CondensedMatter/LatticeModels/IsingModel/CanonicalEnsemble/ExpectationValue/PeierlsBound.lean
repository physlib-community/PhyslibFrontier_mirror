/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.ConstantBoundaryMeasure
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.PeierlsBound
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.HasWallCountBound
import Mathlib.Tactic.Linarith
/-!

# Peierls criterion for phase coexistence

## i. Overview

With plus boundary spins, the magnetisation is one minus twice the probability of
finding a down spin. We bound that probability by summing over minimal separating
walls around the site. If the number of possible interiors grows at most exponentially
in the perimeter, the sum is bounded by a geometric series at low temperature.

The counting estimate need only hold in arbitrarily large volumes containing any
given finite region. This allows the geometry to be studied in boxes even though the
thermodynamic limit runs over all finite regions. No lattice-specific counting estimate
is assumed in the definition of the model.

## ii. Key results

- `IsingModel.expectationValue_up_spinObservable_ge_of_hasWallCountBound` : finite-volume bound.
- `IsingModel.constantBoundaryState_up_spinObservable_ge_of_hasWallCountBound` : lower bound
  on spontaneous magnetisation.
- `IsingModel.constantBoundaryMeasure_down_ne_up_of_hasWallCountBound` : coexistence criterion.

## iii. Table of contents

- A. Finite-volume magnetisation
- B. Infinite-volume magnetisation and coexistence

## iv. References

- No references.

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin Filter

variable {V : Type} [DecidableEq V] {I : IsingModel V} {Λ : Finset V} {x : V}
  (kB : BoltzmannConstant) (T : Temperature) {C : ℝ}

/-! ## A. Finite-volume magnetisation -/

/-- An exponential bound on the number of minimal wall interiors of each perimeter
bounds the finite-volume plus magnetisation from below when the growth factor times
the Boltzmann factor per broken bond is less than one. -/
lemma expectationValue_up_spinObservable_ge_of_hasWallCountBound
    (hwalls : I.HasWallCountBound Λ x C)
    (hC : 0 ≤ C) (hr : C * Real.exp (-T.β kB * (2 * I.coupling)) < 1) :
    1 - 2 * ((1 - C * Real.exp (-T.β kB * (2 * I.coupling)))⁻¹ - 1) ≤
      I.expectationValue Λ (fun _ => up) kB T (spinObservable x).1 := by
  rw [expectationValue_spinObservable_eq_sub]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left ((I.peierls_bound_down Λ kB T x).trans
    (sum_minimalWallInteriors_le_of_hasWallCountBound kB T hwalls hC hr)) (by norm_num)) _

/-! ## B. Infinite-volume magnetisation and coexistence -/

variable (hJ : 0 ≤ I.coupling)

/-- The ferromagnetic plus magnetisation has a lower bound if each finite region lies in
some volume satisfying a uniform exponential bound on minimal wall counts and the growth
factor times the Boltzmann factor per broken bond is less than one. -/
lemma constantBoundaryState_up_spinObservable_ge_of_hasWallCountBound
    (hvol : ∀ Δ : Finset V, ∃ Λ : Finset V, Δ ⊆ Λ ∧ I.HasWallCountBound Λ x C)
    (hC : 0 ≤ C) (hr : C * Real.exp (-T.β kB * (2 * I.coupling)) < 1) :
    1 - 2 * ((1 - C * Real.exp (-T.β kB * (2 * I.coupling)))⁻¹ - 1) ≤
      constantBoundaryState hJ kB T up (spinObservable x) := by
  apply ge_of_tendsto (tendsto_expectationValue_constantBoundaryState hJ kB T up _)
  refine Eventually.of_forall fun Δ => ?_
  obtain ⟨Λ, hΛ, hwalls⟩ := hvol Δ
  exact (expectationValue_up_spinObservable_ge_of_hasWallCountBound kB T hwalls hC hr).trans
    (antitone_expectationValue_up kB T hJ (f := (spinObservable x).1)
      (fun _ _ h => toReal_monotone (h x)) hΛ)

/-- The ferromagnetic plus and minus Gibbs measures differ if minimal wall counts around a fixed
site admit a uniform exponential bound in arbitrarily large enclosing volumes and the
growth factor times the Boltzmann factor per broken bond is less than one third. -/
lemma constantBoundaryMeasure_down_ne_up_of_hasWallCountBound
    (hvol : ∀ Δ : Finset V, ∃ Λ : Finset V, Δ ⊆ Λ ∧ I.HasWallCountBound Λ x C)
    (hC : 0 ≤ C) (hr : C * Real.exp (-T.β kB * (2 * I.coupling)) < 1 / 3) :
    constantBoundaryMeasure hJ kB T down ≠ constantBoundaryMeasure hJ kB T up := by
  intro heq
  have hs := (existsUnique_isGibbsMeasure_iff_constantBoundaryMeasure_down_eq_up hJ kB T).mpr heq
  rw [existsUnique_isGibbsMeasure_iff_isGibbsState,
    existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up kB T hJ,
    constantBoundaryState_down_eq_up_iff] at hs
  have hb := constantBoundaryState_up_spinObservable_ge_of_hasWallCountBound kB T hJ hvol hC
    (hr.trans (by norm_num))
  rw [hs x] at hb
  have hi : (1 - C * Real.exp (-T.β kB * (2 * I.coupling)))⁻¹ < 3 / 2 := by
    rw [inv_eq_one_div, div_lt_iff₀ (by linarith : 0 < 1 - C * Real.exp
      (-T.β kB * (2 * I.coupling)))]
    linarith
  linarith

end Physlib.CondensedMatter.IsingModel
