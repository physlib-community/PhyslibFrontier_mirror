/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.IsGibbsState
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.LocalState
/-!

# Infinite-volume Gibbs measures of the classical Ising model

## i. Overview

We impose the Dobrushin–Lanford–Ruelle equations on a probability measure on configurations.
Resampling any finite region with its exterior spins held fixed must preserve the probability
of each finite spin pattern. The observed sites need not lie inside the resampled region.

These equations are equivalent to the Gibbs state condition on local expectations. This gives
bounds and uniqueness results for measures without assuming that every state has already been
represented by a measure. The high temperature bounds are sufficient, not sharp.

## ii. Key results

- `IsingModel.IsGibbsMeasure` : invariance of finite pattern probabilities.
- `IsingModel.isGibbsMeasure_iff` : equivalence with the local expectation equations.
- `IsingModel.existsUnique_isGibbsMeasure_iff_isGibbsState` : equivalence of uniqueness criteria.
- `IsingModel.squareLattice_subsingleton_isGibbsMeasure_of_tanh_lt` : at most one Gibbs
  measure in a high temperature regime.

## iii. Table of contents

- A. The finite pattern equations
- B. Bounds and uniqueness
- C. Representation and existence

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Definition 2.1](https://arxiv.org/html/math/9905031#S2.E3).
  [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open MeasureTheory IsingSpin Filter Topology Crystal

variable {V : Type} [DecidableEq V]

/-! ## A. The finite pattern equations -/

/-- A Gibbs measure is a probability distribution on configurations for which thermal
resampling of any finite region preserves all finite pattern probabilities. -/
structure IsGibbsMeasure (I : IsingModel V) (kB : BoltzmannConstant) (T : Temperature)
    (μ : Measure (V → IsingSpin)) : Prop where
  /-- The total probability is one. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The probability of each pattern agrees with its average probability after resampling. -/
  pattern : ∀ (Λ S : Finset V) (ρ : S → IsingSpin),
    (∫ τ, I.expectationValue Λ τ kB T (cylinderObservable S {ρ}).1 ∂μ) =
      (μ.map S.restrict).real {ρ}

variable {I : IsingModel V} {kB : BoltzmannConstant} {T : Temperature}
  {μ : Measure (V → IsingSpin)}

/-- A probability measure is Gibbs exactly when its local expectations form a Gibbs state. -/
lemma isGibbsMeasure_iff [IsProbabilityMeasure μ] :
    I.IsGibbsMeasure kB T μ ↔ I.IsGibbsState kB T (localState μ) := by
  constructor
  · intro hμ
    refine ⟨localState_one μ, fun h => localState_mono h, ?_⟩
    intro f Λ
    let resample : localObservables V →ₗ[ℝ] localObservables V :=
      { toFun := fun g => ⟨_, expectationValue_mem_localObservables I Λ kB T g.2⟩
        map_add' := fun g g' => Subtype.ext (funext fun τ =>
          map_add (I.expectationValue Λ τ kB T) g.1 g'.1)
        map_smul' := fun c g => Subtype.ext (funext fun τ =>
          map_smul (I.expectationValue Λ τ kB T) c g.1) }
    have he : (localState μ).comp resample = localState μ := by
      apply linearMap_eq_of_eq_on_cylinderObservable
      intro S ρ
      rw [localState_cylinderObservable]
      exact hμ.pattern Λ S ρ
    exact LinearMap.congr_fun he f
  · intro h
    refine ⟨inferInstance, fun Λ S ρ => ?_⟩
    rw [← localState_cylinderObservable]
    exact h.expectationValue _ Λ

/-- Thermal resampling preserves the expectation of every local observable in a Gibbs measure. -/
lemma IsGibbsMeasure.expectationValue (hμ : I.IsGibbsMeasure kB T μ)
    (Λ : Finset V) (f : localObservables V) :
    (∫ τ, I.expectationValue Λ τ kB T f.1 ∂μ) = ∫ τ, f.1 τ ∂μ := by
  let := hμ.isProbabilityMeasure
  exact (isGibbsMeasure_iff.mp hμ).expectationValue f Λ

/-- In a Gibbs measure, thermal resampling preserves the probability of every event involving
finitely many spins. -/
lemma IsGibbsMeasure.cylinderObservable (hμ : I.IsGibbsMeasure kB T μ)
    (Λ S : Finset V) (A : Set (S → IsingSpin)) :
    (∫ τ, I.expectationValue Λ τ kB T (cylinderObservable S A).1 ∂μ) =
      (μ.map S.restrict).real A := by
  let := hμ.isProbabilityMeasure
  rw [hμ.expectationValue]
  exact localState_cylinderObservable S A

/-! ## B. Bounds and uniqueness -/

variable (hJ : 0 ≤ I.coupling)

/-- The minus and plus states bound the expectation of every increasing local observable
in any ferromagnetic Gibbs measure. -/
lemma IsGibbsMeasure.integral_mem_Icc (hμ : I.IsGibbsMeasure kB T μ)
    {f : localObservables V} (hf : Monotone f.1) :
    (∫ τ, f.1 τ ∂μ) ∈ Set.Icc (constantBoundaryState hJ kB T down f)
      (constantBoundaryState hJ kB T up f) := by
  let := hμ.isProbabilityMeasure
  have h := isGibbsMeasure_iff.mp hμ
  exact ⟨h.constantBoundaryState_down_le hJ hf, h.le_constantBoundaryState_up hJ hf⟩

include hJ in
/-- If the ferromagnetic Gibbs state is unique, the expectation of any local observable
converges to its expectation under any given Gibbs measure as finite regions grow to exhaust
the lattice, with arbitrary boundary conditions on each region. -/
lemma IsGibbsMeasure.tendsto_expectationValue (hμ : I.IsGibbsMeasure kB T μ)
    (h : ∃! ω, I.IsGibbsState kB T ω) (f : localObservables V) (τ : Finset V → V → IsingSpin) :
    Tendsto (fun Λ => I.expectationValue Λ (τ Λ) kB T f.1) atTop (𝓝 (∫ σ, f.1 σ ∂μ)) := by
  let := hμ.isProbabilityMeasure
  exact (isGibbsMeasure_iff.mp hμ).tendsto_expectationValue kB T hJ h f τ

/-- Uniqueness of the Gibbs state rules out distinct Gibbs measures. -/
lemma subsingleton_isGibbsMeasure_of_existsUnique_isGibbsState
    (h : ∃! ω, I.IsGibbsState kB T ω) : Set.Subsingleton {μ | I.IsGibbsMeasure kB T μ} := by
  intro μ hμ ν hν
  let := IsGibbsMeasure.isProbabilityMeasure hμ
  let := IsGibbsMeasure.isProbabilityMeasure hν
  exact localState_injective (h.unique (isGibbsMeasure_iff.mp hμ) (isGibbsMeasure_iff.mp hν))

include hJ in
/-- A bounded coordination number ensures at most one ferromagnetic Gibbs measure at
sufficiently high temperature. Physlib sets the inverse temperature to zero at zero temperature. -/
lemma subsingleton_isGibbsMeasure_of_mul_tanh_lt_one {Δ : ℕ}
    (hΔ : ∀ x, I.graph.degree x ≤ Δ) (h : Δ * Real.tanh (T.β kB * I.coupling) < 1) :
    Set.Subsingleton {μ | I.IsGibbsMeasure kB T μ} :=
  subsingleton_isGibbsMeasure_of_existsUnique_isGibbsState
    (existsUnique_isGibbsState_of_mul_tanh_lt_one kB T hJ hΔ h)

/-- Vanishing plus magnetisation at the origin rules out distinct Gibbs measures on the
ferromagnetic square lattice. -/
lemma squareLattice_subsingleton_isGibbsMeasure_of_eq_zero {J : ℝ} (hJ : 0 ≤ J)
    (h : constantBoundaryState (I := squareLattice J) hJ kB T up
      (spinObservable (Site.ref default)) = 0) :
    Set.Subsingleton {μ | (squareLattice J).IsGibbsMeasure kB T μ} :=
  subsingleton_isGibbsMeasure_of_existsUnique_isGibbsState
    ((squareLattice_existsUnique_isGibbsState_iff kB T hJ).2 h)

/-- The ferromagnetic square lattice has at most one Gibbs measure when the hyperbolic tangent
of the inverse temperature times the coupling is below one quarter.
Physlib sets the inverse temperature to zero at zero temperature. -/
lemma squareLattice_subsingleton_isGibbsMeasure_of_tanh_lt {J : ℝ} (hJ : 0 ≤ J)
    (h : Real.tanh (T.β kB * J) < 1 / 4) :
    Set.Subsingleton {μ | (squareLattice J).IsGibbsMeasure kB T μ} :=
  subsingleton_isGibbsMeasure_of_existsUnique_isGibbsState
    (squareLattice_existsUnique_isGibbsState_of_tanh_lt kB T hJ h)

/-! ## C. Representation and existence -/

/-- Each Gibbs state of the Ising model comes from a unique Gibbs measure. -/
lemma IsGibbsState.existsUnique_isGibbsMeasure {ω : localObservables V →ₗ[ℝ] ℝ}
    (hω : I.IsGibbsState kB T ω) :
    ∃! μ, ∃ h : I.IsGibbsMeasure kB T μ,
      let := h.isProbabilityMeasure
      localState μ = ω := by
  obtain ⟨μ, ⟨hp, he⟩, hu⟩ := existsUnique_localState ω hω.mono hω.map_one
  refine ⟨μ, ⟨isGibbsMeasure_iff.mpr (he.symm ▸ hω), he⟩, ?_⟩
  rintro ν ⟨hν, h⟩
  exact hu ν ⟨hν.isProbabilityMeasure, h⟩

/-- Uniqueness of the Ising Gibbs measure is equivalent to uniqueness of the Gibbs state
on local observables. -/
lemma existsUnique_isGibbsMeasure_iff_isGibbsState :
    (∃! μ, I.IsGibbsMeasure kB T μ) ↔ ∃! ω, I.IsGibbsState kB T ω := by
  constructor
  · rintro ⟨μ, hμ, hu⟩
    let := hμ.isProbabilityMeasure
    refine ⟨localState μ, isGibbsMeasure_iff.mp hμ, ?_⟩
    intro ω hω
    obtain ⟨ν, ⟨hν, he⟩, _⟩ := hω.existsUnique_isGibbsMeasure
    obtain rfl := hu ν hν
    exact he.symm
  · intro h
    obtain ⟨ω, hω⟩ := h.exists
    obtain ⟨μ, ⟨hμ, _⟩, _⟩ := hω.existsUnique_isGibbsMeasure
    exact ⟨μ, hμ, fun _ hν => subsingleton_isGibbsMeasure_of_existsUnique_isGibbsState h hν hμ⟩

include hJ in
/-- A ferromagnetic Ising Gibbs measure is unique exactly when the plus magnetisation
vanishes at every site. -/
lemma existsUnique_isGibbsMeasure_iff :
    (∃! μ, I.IsGibbsMeasure kB T μ) ↔
      ∀ x, constantBoundaryState hJ kB T up (spinObservable x) = 0 :=
  existsUnique_isGibbsMeasure_iff_isGibbsState.trans (existsUnique_isGibbsState_iff kB T hJ)

include hJ in
/-- A ferromagnet with bounded coordination number has a unique Gibbs measure at sufficiently
high temperature. Physlib sets the inverse temperature to zero at zero temperature. -/
lemma existsUnique_isGibbsMeasure_of_mul_tanh_lt_one {Δ : ℕ}
    (hΔ : ∀ x, I.graph.degree x ≤ Δ) (h : Δ * Real.tanh (T.β kB * I.coupling) < 1) :
    ∃! μ, I.IsGibbsMeasure kB T μ :=
  existsUnique_isGibbsMeasure_iff_isGibbsState.mpr
    (existsUnique_isGibbsState_of_mul_tanh_lt_one kB T hJ hΔ h)

/-- On the ferromagnetic square lattice the Gibbs measure is unique exactly when the plus
magnetisation at the origin vanishes. -/
lemma squareLattice_existsUnique_isGibbsMeasure_iff {J : ℝ} (hJ : 0 ≤ J) :
    (∃! μ, (squareLattice J).IsGibbsMeasure kB T μ) ↔
      constantBoundaryState (I := squareLattice J) hJ kB T up
        (spinObservable (Site.ref default)) = 0 :=
  existsUnique_isGibbsMeasure_iff_isGibbsState.trans
    (squareLattice_existsUnique_isGibbsState_iff kB T hJ)

/-- The ferromagnetic square lattice has a unique Gibbs measure when the hyperbolic tangent
of the inverse temperature times the coupling is below one quarter.
Physlib sets the inverse temperature to zero at zero temperature. -/
lemma squareLattice_existsUnique_isGibbsMeasure_of_tanh_lt {J : ℝ} (hJ : 0 ≤ J)
    (h : Real.tanh (T.β kB * J) < 1 / 4) :
    ∃! μ, (squareLattice J).IsGibbsMeasure kB T μ :=
  existsUnique_isGibbsMeasure_iff_isGibbsState.mpr
    (squareLattice_existsUnique_isGibbsState_of_tanh_lt kB T hJ h)

end Physlib.CondensedMatter.IsingModel
