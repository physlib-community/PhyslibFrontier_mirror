/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingModel.CanonicalEnsemble.Basic
public import PhyslibFrontier.CondensedMatter.LatticeModels.IsingSpin.LocalObservables
/-!

# Expectation values in the Ising model

## i. Overview

An observable assigns a real number to every spin configuration of the lattice. Examples are the
value of the spin at a site, whose expectation value is the magnetisation there, and the product
of the values of two spins, whose expectation value is their correlation.

The expectation value in a finite region `Λ` is the average over the Gibbs distribution of the
spins in `Λ`. The spins outside `Λ` are held fixed at the boundary condition `τ`. It is linear in
the observable.

For nested regions `Λ ⊆ Λ'` the average over the spins of `Λ'` can be taken in two steps. The
spins of `Λ` are averaged first, with all other spins fixed, and the remaining spins afterwards.
This is the consistency of the Gibbs distributions, written for expectation values.

The finite-volume expectation value of a local observable is a local observable of the boundary
condition.

Flipping every boundary spin reverses the magnetisation. A symmetry of the lattice, such as a
translation, relates the expectation values in a region to those in its image.

## ii. Key results

- `IsingModel.expectationValue` : the expectation value of an observable in a finite region with a
  boundary condition.
- `IsingModel.expectationValue_expectationValue_of_subset` : averaging first over a smaller
  region does not change the expectation value in a larger region.
- `IsingModel.expectationValue_neg_toReal` : flipping the boundary condition reverses the
  magnetisation.
- `IsingModel.expectationValue_mem_localObservables` : the finite-volume expectation value of a
  local observable is local in the boundary condition.

## iii. Table of contents

- A. The expectation value of an observable
- B. Nested regions
- C. The spin flip
- D. Symmetries of the lattice
- E. Dependence on the boundary spins

## iv. References

* H.-O. Georgii, O. Häggström and C. Maes, The random geometry of equilibrium phases, Section 2.6,
  [equation (4)](https://arxiv.org/html/math/9905031#S2.E4) (the finite-volume Gibbs distribution)
  and the text after [equation (5)](https://arxiv.org/html/math/9905031#S2.E5) (the compatibility
  of the distributions of nested regions). [ref: georgii_haggstrom_maes_1999]

-/

@[expose] public section

namespace Physlib.CondensedMatter

namespace IsingModel

open MeasureTheory CanonicalEnsemble IsingSpin

variable {V : Type} [DecidableEq V] (I : IsingModel V) (Λ : Finset V) (τ : V → IsingSpin)
  (kB : BoltzmannConstant) (T : Temperature)

/-! ## A. The expectation value of an observable -/

/-- The expectation value of an observable `f` in the canonical ensemble of the finite region `Λ`
with the boundary condition `τ`. -/
noncomputable def expectationValue : ((V → IsingSpin) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ σ, f (withBoundaryCondition σ τ) ∂(I.canonicalEnsemble Λ τ).μProd kB T
  map_add' _ _ := integral_add .of_finite .of_finite
  map_smul' c _ := integral_const_mul c _

/-- The expectation value of an observable is the average of its values over the configurations of
the region, weighted by their probabilities. -/
lemma expectationValue_eq_sum (f : (V → IsingSpin) → ℝ) :
    I.expectationValue Λ τ kB T f = ∑ σ : Λ → IsingSpin,
      (I.canonicalEnsemble Λ τ).probability kB T σ * f (withBoundaryCondition σ τ) := by
  refine (integral_fintype .of_finite).trans ?_
  simp only [μProd_of_fintype, smul_eq_mul]

/-- An observable with the same value `c` in every configuration has the expectation value `c`. -/
@[simp] lemma expectationValue_const (c : ℝ) :
    I.expectationValue Λ τ kB T (fun _ => c) = c := by
  rw [expectationValue_eq_sum, ← Finset.sum_mul, sum_probability_eq_one, one_mul]

/-- The local magnetisation equals one minus twice the probability of a down spin. -/
lemma expectationValue_spinObservable_eq_sub (x : V) :
    I.expectationValue Λ τ kB T (spinObservable x).1 = 1 - 2 *
      ∑ σ ∈ Finset.univ.filter (fun σ : Λ → IsingSpin => withBoundaryCondition σ τ x = down),
        (I.canonicalEnsemble Λ τ).probability kB T σ := by
  rw [expectationValue_eq_sum, Finset.sum_filter, Finset.mul_sum,
    ← sum_probability_eq_one kB (I.canonicalEnsemble Λ τ) T, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [spinObservable_apply]
  cases withBoundaryCondition σ τ x <;> simp
  ring

variable {f g : (V → IsingSpin) → ℝ}

/-- An observable that is larger in every configuration has a larger expectation value. -/
lemma expectationValue_mono (h : f ≤ g) :
    I.expectationValue Λ τ kB T f ≤ I.expectationValue Λ τ kB T g := by
  rw [expectationValue_eq_sum, expectationValue_eq_sum]
  exact Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (h _) (probability_nonneg_finite kB _ T σ)

/-- The magnitude of an expectation value is at most any bound `C` on the magnitude of the
observable. -/
lemma abs_expectationValue_le {C : ℝ} (h : ∀ σ, |f σ| ≤ C) :
    |I.expectationValue Λ τ kB T f| ≤ C := by
  rw [abs_le, ← I.expectationValue_const Λ τ kB T C, ← map_neg]
  exact ⟨I.expectationValue_mono Λ τ kB T fun σ => (abs_le.1 (h σ)).1,
    I.expectationValue_mono Λ τ kB T fun σ => (abs_le.1 (h σ)).2⟩

/-! ## B. Nested regions -/

variable {Λ} in
/-- For nested regions, averaging an observable first over the spins of the smaller region `Λ` and
then over those of the larger region `Λ'` gives its expectation value in `Λ'`. -/
lemma expectationValue_expectationValue_of_subset {Λ' : Finset V} (h : Λ ⊆ Λ')
    (f : (V → IsingSpin) → ℝ) :
    I.expectationValue Λ' τ kB T (fun η => I.expectationValue Λ η kB T f) =
      I.expectationValue Λ' τ kB T f := by
  simp only [expectationValue_eq_sum]
  conv_rhs =>
    enter [2, σ]
    rw [canonicalEnsemble_probability_of_subset I τ kB T h σ, Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum, ← Fintype.sum_prod_type']
  rw [← (exchangeOfSubset_involutive h τ).bijective.sum_comp]
  refine Finset.sum_congr rfl fun ⟨σ, ρ⟩ _ => ?_
  simp only [exchangeOfSubset_mk, withBoundaryCondition_of_subset h,
    canonicalEnsemble_withBoundaryCondition, withBoundaryCondition_withBoundaryCondition,
    withBoundaryCondition_restrict_self_of_subset h, mul_assoc]

/-! ## C. The spin flip -/

/-- The expectation value of an observable with the boundary condition flipped is that of the
observable evaluated on flipped spins. -/
lemma expectationValue_neg (f : (V → IsingSpin) → ℝ) :
    I.expectationValue Λ (-τ) kB T f = I.expectationValue Λ τ kB T fun σ => f (-σ) := by
  rw [expectationValue_eq_sum, expectationValue_eq_sum, ← Equiv.sum_comp (Equiv.neg _)]
  simp only [Equiv.neg_apply, canonicalEnsemble_neg_probability, withBoundaryCondition_neg]

/-- Flipping the boundary condition reverses the sign of the magnetisation at the site `x`. -/
lemma expectationValue_neg_toReal (x : V) :
    I.expectationValue Λ (-τ) kB T (fun σ => (σ x).toReal) =
      -I.expectationValue Λ τ kB T fun σ => (σ x).toReal := by
  rw [expectationValue_neg, ← map_neg]
  congr 1
  funext σ
  simp

/-! ## D. Symmetries of the lattice -/

variable {I} in
/-- A symmetry `φ` of the lattice relates the expectation values in the image of a region to those
in the region itself. The boundary condition `τ` is relabelled by `φ`. The observable is evaluated
on configurations relabelled by the inverse of `φ`. -/
lemma expectationValue_image (φ : I.graph ≃g I.graph) (f : (V → IsingSpin) → ℝ) :
    I.expectationValue (Λ.image φ) τ kB T f =
      I.expectationValue Λ (τ ∘ φ) kB T fun σ => f (σ ∘ φ.symm) := by
  rw [expectationValue_eq_sum, expectationValue_eq_sum,
    ← Equiv.sum_comp (configurationEquiv Λ φ).toEquiv]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have h : withBoundaryCondition (configurationEquiv Λ φ σ) (τ ∘ φ) =
      withBoundaryCondition σ τ ∘ φ := (withBoundaryCondition_comp φ.injective Λ σ τ).symm
  rw [canonicalEnsemble_image_probability, MeasurableEquiv.coe_toEquiv, h, Function.comp_assoc,
    RelIso.self_comp_symm, Function.comp_id]

/-! ## E. Dependence on the boundary spins -/

/-- The expectation value of a local observable in a finite region is a local observable of the
boundary condition. -/
lemma expectationValue_mem_localObservables (hf : f ∈ localObservables V) :
    (fun η => I.expectationValue Λ η kB T f) ∈ localObservables V := by
  obtain ⟨S, hS⟩ := hf
  refine ⟨S ∪ Λ.biUnion fun x => I.graph.neighborFinset x, fun η η' h => ?_⟩
  have hI : I.canonicalEnsemble Λ η = I.canonicalEnsemble Λ η' :=
    canonicalEnsemble_congr fun x hx y _ hxy => h y (Finset.mem_union_right S
      (Finset.mem_biUnion.2 ⟨x, hx, (I.graph.mem_neighborFinset x y).2 hxy⟩))
  simp only [expectationValue_eq_sum, hI]
  refine Finset.sum_congr rfl fun σ _ => congrArg _ (hS fun y hy => ?_)
  by_cases hyΛ : y ∈ Λ
  · simp only [withBoundaryCondition_apply_of_mem _ _ hyΛ]
  · simp only [withBoundaryCondition_apply_of_notMem _ _ hyΛ]
    exact h y (Finset.mem_union_left _ hy)

end IsingModel

end Physlib.CondensedMatter
