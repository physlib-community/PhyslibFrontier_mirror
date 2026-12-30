/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.ExpectationValue.ConstantBoundaryState
public import Mathlib.Analysis.Convex.Extreme
/-!

# Gibbs states of the classical Ising model

## i. Overview

We describe a state by the expectation values it assigns to local observables on the whole
lattice. The Dobrushin–Lanford–Ruelle (DLR) equations require these expectations to be unchanged
by resampling any finite region from its Gibbs distribution with the exterior spins held fixed.
We work directly with linear functionals, without assuming a representing probability measure.

In a ferromagnet the minus and plus states bound every Gibbs state on increasing observables.
Neither can be a nontrivial mixture of other Gibbs states. The two coincide precisely when the
Gibbs state is unique. On the square lattice this reduces uniqueness to a measurement of the
plus magnetisation at the origin. The high temperature bound below is sufficient, not sharp.
Physlib assigns inverse temperature zero at zero temperature, so the high temperature results
at that input do not describe the physical zero temperature limit.

## ii. Key results

- `IsingModel.IsGibbsState` : the DLR condition for a normalised positive linear functional.
- `IsingModel.IsGibbsState.constantBoundaryState_down_le` and
  `IsingModel.IsGibbsState.le_constantBoundaryState_up` : bounds on increasing observables.
- `IsingModel.constantBoundaryState_mem_extremePoints` : extremality of both states.
- `IsingModel.squareLattice_existsUnique_isGibbsState_iff` : the magnetisation criterion.

## iii. Table of contents

- A. Gibbs states and mixtures
- B. Bounds on increasing observables
- C. Extremality and uniqueness
- D. The square lattice

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases,
  [Definition 2.1](https://arxiv.org/html/math/9905031#S2.E3),
  [equation (15)](https://arxiv.org/html/math/9905031#S4.E15) and
  [Theorem 4.15](https://arxiv.org/html/math/9905031#S4.Thmthm15).
  [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter.IsingModel

open Filter Topology IsingSpin Crystal

variable {V : Type} [DecidableEq V]

/-! ## A. Gibbs states and mixtures -/

/-- A Gibbs state assigns normalised, positive expectations to local observables and satisfies
the Dobrushin–Lanford–Ruelle equations for every finite region. -/
structure IsGibbsState (I : IsingModel V) (kB : BoltzmannConstant) (T : Temperature)
    (ω : localObservables V →ₗ[ℝ] ℝ) : Prop where
  /-- The constant observable one has expectation one. -/
  map_one : ω 1 = 1
  /-- Expectations preserve pointwise inequalities between observables. -/
  mono : ∀ {f g : localObservables V}, f.1 ≤ g.1 → ω f ≤ ω g
  /-- Resampling a finite region leaves the expectation of every local observable unchanged. -/
  expectationValue : ∀ (f : localObservables V) (Λ : Finset V),
    ω ⟨_, expectationValue_mem_localObservables I Λ kB T f.2⟩ = ω f

variable {I : IsingModel V} {kB : BoltzmannConstant} {T : Temperature}
  {ω η : localObservables V →ₗ[ℝ] ℝ} {f : localObservables V}

/-- A constant local observable has its own value as expectation in every Gibbs state. -/
lemma IsGibbsState.map_smul_one (hω : I.IsGibbsState kB T ω) (c : ℝ) :
    ω (c • 1) = c := by
  rw [map_smul, hω.map_one, smul_eq_mul, mul_one]

/-- A statistical mixture of Gibbs states at the same temperature is a Gibbs state. -/
lemma convex_setOf_isGibbsState (I : IsingModel V) (kB : BoltzmannConstant) (T : Temperature) :
    Convex ℝ {ω | I.IsGibbsState kB T ω} := by
  intro ω hω η hη a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simp only [LinearMap.add_apply, LinearMap.smul_apply, IsGibbsState.map_one hω,
      IsGibbsState.map_one hη, smul_eq_mul, mul_one, hab]
  · intro f g h
    exact add_le_add (mul_le_mul_of_nonneg_left (IsGibbsState.mono hω h) ha)
      (mul_le_mul_of_nonneg_left (IsGibbsState.mono hη h) hb)
  · intro f Λ
    simp only [LinearMap.add_apply, LinearMap.smul_apply,
      IsGibbsState.expectationValue hω, IsGibbsState.expectationValue hη]

variable (hJ : 0 ≤ I.coupling)

/-- Both constant boundary conditions give Gibbs states of the ferromagnet. -/
lemma isGibbsState_constantBoundaryState (kB : BoltzmannConstant) (T : Temperature)
    (s : IsingSpin) : I.IsGibbsState kB T (constantBoundaryState hJ kB T s) where
  map_one := constantBoundaryState_one hJ kB T s
  mono := constantBoundaryState_mono hJ kB T s
  expectationValue := constantBoundaryState_expectationValue hJ kB T s

/-! ## B. Bounds on increasing observables -/

include hJ in
/-- With all boundary spins down, finite-volume expectations of increasing observables
bound those in any ferromagnetic Gibbs state from below. -/
lemma IsGibbsState.expectationValue_down_le (hω : I.IsGibbsState kB T ω)
    (hf : Monotone f.1) (Λ : Finset V) :
    I.expectationValue Λ (fun _ => down) kB T f.1 ≤ ω f := by
  rw [← hω.map_smul_one (I.expectationValue Λ _ kB T f.1), ← hω.expectationValue f Λ]
  apply hω.mono
  intro τ
  exact (mul_one _).le.trans
    (expectationValue_mono_boundaryCondition Λ kB T hJ (fun x => down_le (τ x)) hf)

include hJ in
/-- With all boundary spins up, finite-volume expectations of increasing observables
bound those in any ferromagnetic Gibbs state from above. -/
lemma IsGibbsState.le_expectationValue_up (hω : I.IsGibbsState kB T ω)
    (hf : Monotone f.1) (Λ : Finset V) :
    ω f ≤ I.expectationValue Λ (fun _ => up) kB T f.1 := by
  rw [← hω.map_smul_one (I.expectationValue Λ _ kB T f.1), ← hω.expectationValue f Λ]
  apply hω.mono
  intro τ
  exact (expectationValue_mono_boundaryCondition Λ kB T hJ (fun x => le_up (τ x)) hf).trans
    (mul_one _).ge

/-- The minus state minimises expectations of increasing observables among the Gibbs states
of a ferromagnet. -/
lemma IsGibbsState.constantBoundaryState_down_le (hω : I.IsGibbsState kB T ω)
    (hf : Monotone f.1) : constantBoundaryState hJ kB T down f ≤ ω f :=
  le_of_tendsto (tendsto_expectationValue_constantBoundaryState hJ kB T down f)
    (Eventually.of_forall (hω.expectationValue_down_le hJ hf))

/-- The plus state maximises expectations of increasing observables among the Gibbs states
of a ferromagnet. -/
lemma IsGibbsState.le_constantBoundaryState_up (hω : I.IsGibbsState kB T ω)
    (hf : Monotone f.1) : ω f ≤ constantBoundaryState hJ kB T up f :=
  ge_of_tendsto (tendsto_expectationValue_constantBoundaryState hJ kB T up f)
    (Eventually.of_forall (hω.le_expectationValue_up hJ hf))

/-- The magnitude of the magnetisation in any ferromagnetic Gibbs state is at most
the magnetisation in the plus state. -/
lemma IsGibbsState.abs_spinObservable_le (hω : I.IsGibbsState kB T ω) (x : V) :
    |ω (spinObservable x)| ≤ constantBoundaryState hJ kB T up (spinObservable x) := by
  have hf : Monotone (spinObservable x).1 := fun _ _ h => toReal_monotone (h x)
  refine abs_le.2 ⟨?_, hω.le_constantBoundaryState_up hJ hf⟩
  rw [← constantBoundaryState_neg_spinObservable]
  exact hω.constantBoundaryState_down_le hJ hf

/-! ## C. Extremality and uniqueness -/

variable (kB T)

/-- The plus and minus states are extreme points of the set of ferromagnetic Gibbs states. -/
lemma constantBoundaryState_mem_extremePoints (s : IsingSpin) :
    constantBoundaryState hJ kB T s ∈ Set.extremePoints ℝ {ω | I.IsGibbsState kB T ω} := by
  refine mem_extremePoints_iff_left.2 ⟨isGibbsState_constantBoundaryState hJ kB T s, ?_⟩
  rintro ω (hω : I.IsGibbsState kB T ω) η (hη : I.IsGibbsState kB T η) ⟨a, b, ha, hb, hab, he⟩
  apply linearMap_eq_of_eq_on_monotone
  intro f hf
  have he' := LinearMap.congr_fun he f
  simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at he'
  have hsum := congrArg (fun r => r * constantBoundaryState hJ kB T s f) hab
  cases s with
  | down =>
    refine le_antisymm (le_of_mul_le_mul_left ?_ ha) (hω.constantBoundaryState_down_le hJ hf)
    linarith [mul_le_mul_of_nonneg_left (hη.constantBoundaryState_down_le hJ hf) hb.le]
  | up =>
    refine le_antisymm (hω.le_constantBoundaryState_up hJ hf) (le_of_mul_le_mul_left ?_ ha)
    linarith [mul_le_mul_of_nonneg_left (hη.le_constantBoundaryState_up hJ hf) hb.le]

/-- When the plus and minus states of a ferromagnet coincide, every Gibbs state equals
the plus state. -/
lemma IsGibbsState.eq_constantBoundaryState_up (hω : I.IsGibbsState kB T ω)
    (h : constantBoundaryState hJ kB T down = constantBoundaryState hJ kB T up) :
    ω = constantBoundaryState hJ kB T up := by
  apply linearMap_eq_of_eq_on_monotone
  intro f hf
  exact le_antisymm (hω.le_constantBoundaryState_up hJ hf)
    (h ▸ hω.constantBoundaryState_down_le hJ hf)

/-- A ferromagnet has a unique Gibbs state exactly when the minus and plus states coincide. -/
lemma existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up :
    (∃! ω, I.IsGibbsState kB T ω) ↔
      constantBoundaryState hJ kB T down = constantBoundaryState hJ kB T up := by
  have hs := isGibbsState_constantBoundaryState hJ kB T
  exact ⟨fun h => h.unique (hs down) (hs up), fun h =>
    ⟨_, hs up, fun _ hω => hω.eq_constantBoundaryState_up kB T hJ h⟩⟩

/-- A ferromagnet has a unique Gibbs state exactly when the plus magnetisation vanishes
at every site. -/
lemma existsUnique_isGibbsState_iff :
    (∃! ω, I.IsGibbsState kB T ω) ↔
      ∀ x, constantBoundaryState hJ kB T up (spinObservable x) = 0 :=
  (existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up kB T hJ).trans
    (constantBoundaryState_down_eq_up_iff hJ kB T)

include hJ in
/-- A ferromagnet with bounded coordination number has a unique Gibbs state at sufficiently
high temperature. Physlib sets the inverse temperature to zero at zero temperature. -/
lemma existsUnique_isGibbsState_of_mul_tanh_lt_one {Δ : ℕ}
    (hΔ : ∀ x, I.graph.degree x ≤ Δ) (h : Δ * Real.tanh (T.β kB * I.coupling) < 1) :
    ∃! ω, I.IsGibbsState kB T ω :=
  (existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up kB T hJ).2
    (constantBoundaryState_down_eq_up_of_mul_tanh_lt_one hJ kB T hΔ h)

include hJ in
/-- With a unique ferromagnetic Gibbs state, arbitrary boundary conditions give its expectations
in the thermodynamic limit. -/
lemma IsGibbsState.tendsto_expectationValue (hω : I.IsGibbsState kB T ω)
    (h : ∃! η, I.IsGibbsState kB T η) (f : localObservables V) (τ : Finset V → V → IsingSpin) :
    Tendsto (fun Λ => I.expectationValue Λ (τ Λ) kB T f.1) atTop (𝓝 (ω f)) := by
  rw [h.unique hω (isGibbsState_constantBoundaryState hJ kB T up)]
  exact tendsto_expectationValue_of_constantBoundaryState_eq hJ kB T f
    ((existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up kB T hJ).1 h) τ

/-! ## D. The square lattice -/

/-- The ferromagnetic square lattice has a unique Gibbs state exactly when the plus
magnetisation vanishes at the origin. -/
lemma squareLattice_existsUnique_isGibbsState_iff {J : ℝ} (hJ : 0 ≤ J) :
    (∃! ω, (squareLattice J).IsGibbsState kB T ω) ↔
      constantBoundaryState (I := squareLattice J) hJ kB T up
        (spinObservable (Site.ref default)) = 0 :=
  (existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up (I := squareLattice J)
    kB T hJ).trans (squareLattice_constantBoundaryState_down_eq_up_iff kB T hJ)

/-- The ferromagnetic square lattice has a unique Gibbs state when the hyperbolic tangent
of the inverse temperature times the coupling is below one quarter.
Physlib sets the inverse temperature to zero at zero temperature. -/
lemma squareLattice_existsUnique_isGibbsState_of_tanh_lt {J : ℝ} (hJ : 0 ≤ J)
    (h : Real.tanh (T.β kB * J) < 1 / 4) : ∃! ω, (squareLattice J).IsGibbsState kB T ω :=
  (existsUnique_isGibbsState_iff_constantBoundaryState_down_eq_up (I := squareLattice J)
    kB T hJ).2 (squareLattice_constantBoundaryState_down_eq_up_of_tanh_lt kB T hJ h)

end Physlib.CondensedMatter.IsingModel
