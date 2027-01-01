/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.PauliLubanskiOperator.Basic
/-!

# Self-adjointness of the massive Pauli–Lubanski operators

## i. Overview

Each component of the Pauli–Lubanski vector is an observable on the massive one-particle
Hilbert space. In momentum space it multiplies the wave function by a Hermitian spin matrix.
This matrix can grow with momentum. Hermiticity alone gives symmetry but does not identify
the domain of the adjoint.

For any measurable choice of standard Lorentz transformations, the adjoint acts by the same
matrix almost everywhere. Its domain is therefore exactly the states for which the product
is square integrable. This holds for any measure on the orbit of the rest momentum. So each
component is self-adjoint.

## ii. Key results

- `Lorentz.ISL2C.coeFn_adjoint_pauliLubanskiOperator` : the action of the adjoint in momentum space.
- `Lorentz.ISL2C.isSelfAdjoint_pauliLubanskiOperator` : each component is self-adjoint.

## iii. Table of contents

- A. The adjoint
- B. Self-adjointness

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (63),
  the relation between spin and the Pauli–Lubanski vector.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E63>. [ref: polyzou2012_spin]
* Wikipedia, Self-adjoint operator, section Multiplication operator form of the spectral theorem,
  for the scalar analogue of the domain used here.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Multiplication_operator_form_of_the_spectral_theorem>
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MeasureTheory Filter

variable {c : SpeedOfLight} {m : ℝ}

local notation "Ω" => Set.Elem (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))

variable (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
  (L : StandardLorentzTransformation (restMomentum c m : Vector 3))
  (n : ℕ) (hL : Measurable fun p => (L p).1) (μ : Fin 1 ⊕ Fin 3)

local notation "V" => EuclideanSpace ℂ (Fin (n + 1))
local notation "M" => fun k : Ω => Matrix.toEuclideanCLM (n := Fin (n + 1)) (𝕜 := ℂ)
  (pauliLubanskiMatrix L n (k : Vector 3) μ)

include hL

/-!

## A. The adjoint

-/

lemma coeFn_adjoint_pauliLubanskiOperator_of_norm_le (r : ℝ)
    (g : (pauliLubanskiOperator ρ L n μ).adjoint.domain) :
    ∀ᵐ (k : Ω) ∂ρ, ‖(k : Vector 3)‖ ≤ r →
      (pauliLubanskiOperator ρ L n μ).adjoint g k = M k ((g : Lp V 2 ρ) k) := by
  set w := (pauliLubanskiOperator ρ L n μ).adjoint g
  set S := {k : Ω | ‖(k : Vector 3)‖ ≤ r}
  have hS : MeasurableSet S :=
    measurableSet_norm_le r
  have hg := (Lp.memLp (g : Lp V 2 ρ)).indicator hS.nullMeasurableSet
  have hMg : MemLp (S.indicator fun k => M k ((g : Lp V 2 ρ) k)) 2 ρ := by
    have hx := toLp_indicator_mem_domain_pauliLubanskiOperator ρ L n hL μ r hg
    refine ((mem_domain_pauliLubanskiOperator_iff ρ L n μ _).1 hx).ae_eq ?_
    filter_upwards [hg.coeFn_toLp] with k hk
    rw [hk]
    exact (Set.indicator_smul_apply S (M) (g : Lp V 2 ρ) k).symm
  have hm : MemLp (S.indicator fun k => w k - M k ((g : Lp V 2 ρ) k)) 2 ρ := by
    rw [Set.indicator_sub]
    exact ((Lp.memLp w).indicator hS.nullMeasurableSet).sub hMg
  set x := hm.toLp _
  have hxk : (x : Ω → V) =ᵐ[ρ] S.indicator fun k => w k - M k ((g : Lp V 2 ρ) k) :=
    hm.coeFn_toLp
  have hx := toLp_indicator_mem_domain_pauliLubanskiOperator ρ L n hL μ r hm
  have hxx : inner ℂ x x = inner ℂ w x - inner ℂ (g : Lp V 2 ρ)
      (pauliLubanskiOperator ρ L n μ ⟨x, hx⟩) := by
    rw [L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [hxk, coeFn_pauliLubanskiOperator ρ L n μ ⟨x, hx⟩] with k h1 h2
    rw [h2, h1]
    by_cases hk : k ∈ S
    · have h : IsSelfAdjoint (M k) :=
        (isHermitian_pauliLubanskiMatrix L n (k : Vector 3) μ).isSelfAdjoint.map _
      rw [Set.indicator_of_mem hk, inner_sub_left]
      exact congrArg (_ - ·) (h.isSymmetric _ _)
    · rw [Set.indicator_of_notMem hk, inner_zero_left, inner_zero_right, map_zero,
        inner_zero_right, sub_zero]
  have hadj : inner ℂ w x = inner ℂ (g : Lp V 2 ρ) (pauliLubanskiOperator ρ L n μ ⟨x, hx⟩) :=
    LinearPMap.adjoint_isFormalAdjoint (dense_domain_pauliLubanskiOperator ρ L n hL μ) g ⟨x, hx⟩
  rw [hadj, sub_self, inner_self_eq_zero] at hxx
  have hx0 : (x : Ω → V) =ᵐ[ρ] 0 := by
    rw [hxx]
    exact Lp.coeFn_zero _ _ _
  filter_upwards [hxk, hx0] with k h1 h2 hk
  rw [Set.indicator_of_mem (s := S) hk] at h1
  exact sub_eq_zero.mp (h1.symm.trans h2)

/-- The adjoint of each massive Pauli–Lubanski component applies the Pauli–Lubanski matrix
for the same spacetime index to the spin state at almost every four-momentum. -/
lemma coeFn_adjoint_pauliLubanskiOperator (g : (pauliLubanskiOperator ρ L n μ).adjoint.domain) :
    (pauliLubanskiOperator ρ L n μ).adjoint g =ᵐ[ρ] fun k => M k ((g : Lp V 2 ρ) k) := by
  filter_upwards [ae_all_iff.2 fun i : ℕ =>
    coeFn_adjoint_pauliLubanskiOperator_of_norm_le ρ L n hL μ i g] with k hk
  exact hk ⌈‖(k : Vector 3)‖⌉₊ (Nat.le_ceil _)

/-!

## B. Self-adjointness

-/

/-- Each component of the massive Pauli–Lubanski vector is self-adjoint. -/
lemma isSelfAdjoint_pauliLubanskiOperator : IsSelfAdjoint (pauliLubanskiOperator ρ L n μ) := by
  have h : (pauliLubanskiOperator ρ L n μ).adjoint ≤ pauliLubanskiOperator ρ L n μ :=
    ⟨fun g hg => ?_, fun g f hgf => ?_⟩
  · exact LinearPMap.isSelfAdjoint_def.2 (le_antisymm h
      ((isFormalAdjoint_pauliLubanskiOperator ρ L n μ).le_adjoint
        (dense_domain_pauliLubanskiOperator ρ L n hL μ)))
  · exact (Lp.memLp _).ae_eq (coeFn_adjoint_pauliLubanskiOperator ρ L n hL μ ⟨g, hg⟩)
  · refine Lp.ext ((coeFn_adjoint_pauliLubanskiOperator ρ L n hL μ g).trans ?_)
    rw [hgf]
    exact (coeFn_pauliLubanskiOperator ρ L n μ f).symm

end Lorentz.ISL2C
