/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.PeierlsBound
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.SquareLattice.HasWallCountBound
/-!

# Phase coexistence on the square lattice at low temperature

## i. Overview

There are at most `72 ^ n` minimal walls of perimeter `n` around a site of the square lattice.
The Peierls argument then shows that the ferromagnet stays magnetised under plus boundary
conditions at low temperature. Its plus and minus Gibbs measures are distinct when
`log 216 < 2 β J`, where `β` is the inverse temperature and `J` the coupling constant.

## ii. Key results

- `IsingModel.squareLattice_constantBoundaryState_up_spinObservable_ge` : lower bound on the
  plus magnetisation.
- `IsingModel.squareLattice_constantBoundaryMeasure_down_ne_up_of_log_lt` : distinct plus and
  minus measures at low temperature.
- `IsingModel.squareLattice_not_existsUnique_isGibbsMeasure_of_log_lt` : no unique Gibbs measure
  at low temperature.

## iii. Table of contents

- A. Magnetisation and coexistence at low temperature

## iv. References

* R. Peierls, On Ising's model of ferromagnetism, Math. Proc. Camb. Philos. Soc. 32 (1936),
  pp. 477–481, <https://doi.org/10.1017/S0305004100019174> (the Peierls argument for
  spontaneous magnetisation of the two-dimensional Ising model). [ref: peierls_1936]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open IsingSpin Crystal

/-! ## A. Magnetisation and coexistence at low temperature -/

variable (kB : BoltzmannConstant) (T : Temperature) {J : ℝ}

/-- On the ferromagnetic square lattice the plus magnetisation at every site is bounded from
below at low temperature. -/
lemma squareLattice_constantBoundaryState_up_spinObservable_ge (hJ : 0 ≤ J)
    (x : (bravais 2).Site) (hr : 72 * Real.exp (-T.β kB * (2 * J)) < 1) :
    1 - 2 * ((1 - 72 * Real.exp (-T.β kB * (2 * J)))⁻¹ - 1) ≤
      constantBoundaryState (I := squareLattice J) hJ kB T up (spinObservable x) :=
  constantBoundaryState_up_spinObservable_ge_of_hasWallCountBound (I := squareLattice J) kB T hJ
    (exists_squareLattice_hasWallCountBound J x) (by norm_num) hr

/-- The plus and minus Gibbs measures of the ferromagnetic square lattice are distinct at low
temperatures, where twice the inverse temperature times the coupling exceeds `log 216`. -/
lemma squareLattice_constantBoundaryMeasure_down_ne_up_of_log_lt (hJ : 0 ≤ J)
    (hβ : Real.log 216 < 2 * J * T.β kB) :
    constantBoundaryMeasure (I := squareLattice J) hJ kB T down ≠
      constantBoundaryMeasure (I := squareLattice J) hJ kB T up := by
  have hw : Real.exp (-T.β kB * (2 * J)) < 216⁻¹ := by
    rw [← Real.exp_log (show (0 : ℝ) < 216⁻¹ by norm_num), Real.exp_lt_exp, Real.log_inv]
    linarith
  refine constantBoundaryMeasure_down_ne_up_of_hasWallCountBound (I := squareLattice J)
    (x := Site.ref default) (C := 72) kB T hJ (exists_squareLattice_hasWallCountBound J _)
    (by norm_num) ?_
  rw [squareLattice_coupling]
  linarith

/-- The ferromagnetic square lattice does not have a unique Gibbs measure at low temperatures,
where twice the inverse temperature times the coupling exceeds `log 216`. -/
lemma squareLattice_not_existsUnique_isGibbsMeasure_of_log_lt (hJ : 0 ≤ J)
    (hβ : Real.log 216 < 2 * J * T.β kB) :
    ¬ ∃! μ, (squareLattice J).IsGibbsMeasure kB T μ := fun h =>
  squareLattice_constantBoundaryMeasure_down_ne_up_of_log_lt kB T hJ hβ
    ((existsUnique_isGibbsMeasure_iff_constantBoundaryMeasure_down_eq_up
      (I := squareLattice J) hJ kB T).1 h)

end Physlib.CondensedMatter.IsingModel
