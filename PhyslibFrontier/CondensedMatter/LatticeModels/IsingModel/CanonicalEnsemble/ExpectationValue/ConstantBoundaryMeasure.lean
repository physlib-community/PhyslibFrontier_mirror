/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.IsGibbsMeasure
/-!

# Plus and minus Gibbs measures

## i. Overview

Fixing all exterior spins up or all down selects two infinite-volume distributions of
ferromagnetic Ising spins. Their local expectations are the thermodynamic limits with
those boundary conditions. The distributions coincide precisely in the uniqueness regime.

## ii. Key results

- `IsingModel.constantBoundaryMeasure` : the plus and minus measures.
- `IsingModel.isGibbsMeasure_constantBoundaryMeasure` : both satisfy the Gibbs equations.
- `IsingModel.existsUnique_isGibbsMeasure_iff_constantBoundaryMeasure_down_eq_up` :
  uniqueness in terms of the two measures.

## iii. Table of contents

- A. Distributions selected by constant boundary conditions
- B. Coexistence and uniqueness

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Proposition 4.14](https://arxiv.org/html/math/9905031#S4.Thmthm14) (existence and invariance of
  the plus and minus states) and [Theorem 4.15](https://arxiv.org/html/math/9905031#S4.Thmthm15)
  (the plus and minus states and uniqueness). [ref: georgii_haggstrom_maes_1999]
* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases, Section 2.6,
  Definition 2.1 with [equation (3)](https://arxiv.org/html/math/9905031#S2.E3) (the DLR
  condition). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open MeasureTheory IsingSpin Filter Topology Crystal

variable {V : Type} [DecidableEq V] {I : IsingModel V} (hJ : 0 ≤ I.coupling)
  (kB : BoltzmannConstant) (T : Temperature) (s : IsingSpin)

/-! ## A. Distributions selected by constant boundary conditions -/

/-- The infinite-volume Gibbs measure selected by fixing all boundary spins to the same
value `s`, giving the plus measure for up spins and the minus measure for down spins. -/
noncomputable def constantBoundaryMeasure : Measure (V → IsingSpin) :=
  (isGibbsState_constantBoundaryState hJ kB T s).existsUnique_isGibbsMeasure.exists.choose

/-- The plus and minus measures both satisfy the infinite-volume Gibbs equations. -/
lemma isGibbsMeasure_constantBoundaryMeasure :
    I.IsGibbsMeasure kB T (constantBoundaryMeasure hJ kB T s) :=
  (isGibbsState_constantBoundaryState hJ kB T s)
    |>.existsUnique_isGibbsMeasure.exists.choose_spec.choose

instance : IsProbabilityMeasure (constantBoundaryMeasure hJ kB T s) :=
  (isGibbsMeasure_constantBoundaryMeasure hJ kB T s).isProbabilityMeasure

@[simp] lemma localState_constantBoundaryMeasure :
    localState (constantBoundaryMeasure hJ kB T s) = constantBoundaryState hJ kB T s :=
  (isGibbsState_constantBoundaryState hJ kB T s)
    |>.existsUnique_isGibbsMeasure.exists.choose_spec.choose_spec

/-- In the ferromagnetic Ising model with constant boundary spins, local expectations converge
to those of the corresponding infinite-volume measure as the regions exhaust the lattice. -/
lemma tendsto_expectationValue_constantBoundaryMeasure (f : localObservables V) :
    Tendsto (fun Λ => I.expectationValue Λ (fun _ => s) kB T f.1) atTop
      (𝓝 (∫ σ, f.1 σ ∂constantBoundaryMeasure hJ kB T s)) := by
  rw [← localState_apply, localState_constantBoundaryMeasure]
  exact tendsto_expectationValue_constantBoundaryState hJ kB T s f

/-- In the ferromagnetic Ising model with constant boundary spins, finite pattern probabilities
converge to the corresponding marginal probabilities of the infinite-volume measure. -/
lemma tendsto_expectationValue_cylinderObservable (S : Finset V) (A : Set (S → IsingSpin)) :
    Tendsto (fun Λ => I.expectationValue Λ (fun _ => s) kB T (cylinderObservable S A).1)
      atTop (𝓝 (((constantBoundaryMeasure hJ kB T s).map S.restrict).real A)) := by
  rw [← localState_cylinderObservable, localState_apply]
  exact tendsto_expectationValue_constantBoundaryMeasure hJ kB T s _

/-! ## B. Coexistence and uniqueness -/

/-- The ferromagnetic Gibbs measure is unique exactly when the minus and plus measures agree. -/
lemma existsUnique_isGibbsMeasure_iff_constantBoundaryMeasure_down_eq_up :
    (∃! μ, I.IsGibbsMeasure kB T μ) ↔
      constantBoundaryMeasure hJ kB T down = constantBoundaryMeasure hJ kB T up := by
  constructor
  · intro h
    exact h.unique (isGibbsMeasure_constantBoundaryMeasure hJ kB T down)
      (isGibbsMeasure_constantBoundaryMeasure hJ kB T up)
  · intro h
    rw [existsUnique_isGibbsMeasure_iff_isGibbsState,
      existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up kB T hJ,
      ← localState_constantBoundaryMeasure, ← localState_constantBoundaryMeasure]
    congr 1

/-- On the ferromagnetic square lattice the minus and plus measures are distinct exactly
when the plus magnetisation at the origin is nonzero. -/
lemma squareLattice_constantBoundaryMeasure_down_ne_up_iff {J : ℝ} (hJ : 0 ≤ J) :
    constantBoundaryMeasure (I := squareLattice J) hJ kB T down ≠
      constantBoundaryMeasure (I := squareLattice J) hJ kB T up ↔
    constantBoundaryState (I := squareLattice J) hJ kB T up
      (spinObservable (Site.ref default)) ≠ 0 :=
  not_congr ((existsUnique_isGibbsMeasure_iff_constantBoundaryMeasure_down_eq_up
    (I := squareLattice J) hJ kB T).symm.trans (squareLattice_existsUnique_isGibbsMeasure_iff hJ))

end Physlib.CondensedMatter.IsingModel
