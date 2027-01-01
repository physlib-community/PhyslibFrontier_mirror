/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.PauliLubanskiOperator.SelfAdjoint
/-!

# States of bounded four-momentum as a core for the Pauli–Lubanski operators

## i. Overview

Each component of the Pauli–Lubanski vector of a massive particle is an unbounded self-adjoint
operator on the one-particle Hilbert space. Identities such as the value of its Minkowski square
are easiest to state on a set of states where all components can be applied freely. Such a set
should still determine the operator. Such a set is called a core. The closure of the graph of the
operator restricted to it is the whole graph.

The states of bounded four-momentum form such a core for every component, for any measurable
choice of standard Lorentz transformations. A momentum cut-off commutes with each component. So
applying a component to a cut-off state converges to its action on the original state as the
cut-off is lifted. The cut-off uses the Euclidean norm of the four-momentum, not its invariant
mass. The Casimir identities on these states are in `PauliLubanskiOperator/Basic.lean`.

## ii. Key results

- `Lorentz.ISL2C.pauliLubanskiOperator_toLp_indicator` : a momentum cut-off commutes with each
  component.
- `Lorentz.ISL2C.tendsto_pauliLubanskiOperator_toLp_indicator` : convergence of the action on
  states with a momentum cut-off.
- `Lorentz.ISL2C.closure_graph_pauliLubanskiOperator_inter_setOf_ae_eq_zero_of_lt_norm` :
  bounded four-momentum states form a core for every component.

## iii. Table of contents

- A. Momentum cut-offs
- B. The core of states of bounded four-momentum

## iv. References

* Polyzou, Glöckle and Witała, Spin in relativistic quantum theory, section 4, equation (63),
  the relation between spin and the Pauli–Lubanski vector.
  <https://ar5iv.labs.arxiv.org/html/1208.5840#S4.E63>. [ref: polyzou2012_spin]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, equations (5) and (6), the quadratic Casimir operators `P^μ P_μ` and
  `W^μ W_μ`. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Self-adjoint operator, section Multiplication operator form of the spectral theorem,
  for the scalar analogue of the domain used here.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Multiplication_operator_form_of_the_spectral_theorem>
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MeasureTheory Filter
open scoped Topology

variable {c : SpeedOfLight} {m : ℝ}

local notation "Ω" => Set.Elem (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3))

variable (ρ : Measure (MulAction.orbit (restricted 3) (restMomentum c m : Vector 3)))
  (L : StandardLorentzTransformation (restMomentum c m : Vector 3))
  (n : ℕ) (hL : Measurable fun p => (L p).1) (μ : Fin 1 ⊕ Fin 3)

local notation "V" => EuclideanSpace ℂ (Fin (n + 1))

include hL

/-!

## A. Momentum cut-offs

-/

/-- A momentum cut-off commutes with each Pauli–Lubanski component on its domain. -/
lemma pauliLubanskiOperator_toLp_indicator (r : ℝ)
    (f : (pauliLubanskiOperator ρ L n μ).domain) :
    pauliLubanskiOperator ρ L n μ
      ⟨_, toLp_indicator_mem_domain_pauliLubanskiOperator ρ L n hL μ r
        ((Lp.memLp (f : Lp V 2 ρ)).indicator
          (measurableSet_norm_le r).nullMeasurableSet)⟩ =
      ((Lp.memLp (pauliLubanskiOperator ρ L n μ f)).indicator
      (measurableSet_norm_le r).nullMeasurableSet).toLp _ := by
  refine Lp.ext ((coeFn_pauliLubanskiOperator ρ L n μ _).trans ?_)
  filter_upwards [((Lp.memLp (f : Lp V 2 ρ)).indicator
      (measurableSet_norm_le r).nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp (pauliLubanskiOperator ρ L n μ f)).indicator
      (measurableSet_norm_le r).nullMeasurableSet).coeFn_toLp,
    coeFn_pauliLubanskiOperator ρ L n μ f] with k hk hk' h
  rw [hk', hk]
  by_cases hS : k ∈ {k : Ω | ‖(k : Vector 3)‖ ≤ r}
  · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, h]
  · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS, map_zero]

/-- Applying a Pauli–Lubanski component to a state with a momentum cut-off converges in L² to its
action on the original state as the cut-off is lifted. -/
lemma tendsto_pauliLubanskiOperator_toLp_indicator
    (f : (pauliLubanskiOperator ρ L n μ).domain) :
    Tendsto (fun i : ℕ => pauliLubanskiOperator ρ L n μ
      ⟨_, toLp_indicator_mem_domain_pauliLubanskiOperator ρ L n hL μ i
        ((Lp.memLp (f : Lp V 2 ρ)).indicator
          (measurableSet_norm_le i).nullMeasurableSet)⟩) atTop
      (𝓝 (pauliLubanskiOperator ρ L n μ f)) := by
  simp only [pauliLubanskiOperator_toLp_indicator ρ L n hL μ _ f]
  exact tendsto_toLp_indicator_norm_le _

/-!

## B. The core of states of bounded four-momentum

-/

/-- States of bounded four-momentum form a common core for the Pauli–Lubanski components. -/
lemma closure_graph_pauliLubanskiOperator_inter_setOf_ae_eq_zero_of_lt_norm :
    closure {x : Lp V 2 ρ × Lp V 2 ρ | x ∈ (pauliLubanskiOperator ρ L n μ).graph ∧
      ∃ r : ℝ, ∀ᵐ (k : Ω) ∂ρ, r < ‖(k : Vector 3)‖ → x.1 k = 0} =
      ((pauliLubanskiOperator ρ L n μ).graph : Set (Lp V 2 ρ × Lp V 2 ρ)) := by
  refine Set.Subset.antisymm (closure_minimal (fun _ hx => hx.1)
    (isSelfAdjoint_pauliLubanskiOperator ρ L n hL μ).isClosed) ?_
  intro x hx
  obtain ⟨f, rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hx
  have ht := tendsto_toLp_indicator_norm_le (f : Lp V 2 ρ)
  refine mem_closure_of_tendsto (ht.prodMk_nhds
    (tendsto_pauliLubanskiOperator_toLp_indicator ρ L n hL μ f))
    (Eventually.of_forall fun i => ⟨?_, i, toLp_indicator_ae_eq_zero_of_lt_norm
      ((Lp.memLp (f : Lp V 2 ρ)).indicator (measurableSet_norm_le i).nullMeasurableSet)⟩)
  exact (LinearPMap.mem_graph_iff' _).2 ⟨⟨_,
    toLp_indicator_mem_domain_pauliLubanskiOperator ρ L n hL μ i
      ((Lp.memLp (f : Lp V 2 ρ)).indicator (measurableSet_norm_le i).nullMeasurableSet)⟩, rfl⟩

end Lorentz.ISL2C
