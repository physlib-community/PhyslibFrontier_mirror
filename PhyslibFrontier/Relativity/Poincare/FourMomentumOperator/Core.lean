/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.SelfAdjoint
/-!

# States of bounded four-momentum as a core for the four-momentum operators

## i. Overview

The component of the four-momentum of a particle along a four-vector `a` is an unbounded
self-adjoint operator on the one-particle Hilbert space. Each component has its own domain. The
mass-shell condition, the first Casimir operator of the Poincaré group, combines four components,
each applied twice. So it is easiest to state on a set of states on which every component can be
applied any number of times. Such a set should still determine each operator. A set of states in
the domain of an operator is called a core when the closure of the graph of the operator,
restricted to it, is the whole graph.

The states whose wave functions vanish beyond some Euclidean norm of the four-momentum form such a
core for every component. A momentum cut-off commutes with each component. So applying a component
to a cut-off state converges to its action on the original state as the cut-off is lifted. On these
states every component can be applied freely. The square of the four-momentum on them is in
`FourMomentumOperator/Basic.lean`. Poincaré transformations keep these states, by
`Lorentz.ISL2C.inducedUnitaryRepresentation_ae_eq_zero_of_lt_norm`.

## ii. Key results

- `Lorentz.ISL2C.fourMomentumOperator_toLp_indicator` : a momentum cut-off commutes with each
  component of the four-momentum.
- `Lorentz.ISL2C.tendsto_fourMomentumOperator_toLp_indicator` : convergence of the action on
  states with a momentum cut-off.
- `Lorentz.ISL2C.closure_graph_fourMomentumOperator_inter_setOf_ae_eq_zero_of_lt_norm` : states of
  bounded four-momentum form a core for every component.

## iii. Table of contents

- A. Momentum cut-offs
- B. The core of states of bounded four-momentum

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2, equation (5), the quadratic Casimir operator `P^μ P_μ`.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Self-adjoint operator, section Multiplication operator form of the spectral theorem,
  for multiplication operators and their domains.
  <https://en.wikipedia.org/wiki/Self-adjoint_operator#Multiplication_operator_form_of_the_spectral_theorem>
  [ref: wikipedia_self_adjoint_operator]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector LorentzGroup MeasureTheory Filter
open scoped Topology

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (μ : Measure (MulAction.orbit (restricted 3) q)) (a : SpaceTime 3)

/-!

## A. Momentum cut-offs

-/

/-- A momentum cut-off commutes with the four-momentum operator on its domain. -/
lemma fourMomentumOperator_toLp_indicator (r : ℝ)
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    fourMomentumOperator μ a
      ⟨_, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm μ a r _
        (toLp_indicator_ae_eq_zero_of_lt_norm ((Lp.memLp (f : Lp E 2 μ)).indicator
          (measurableSet_norm_le r).nullMeasurableSet))⟩ =
      ((Lp.memLp (fourMomentumOperator μ a f)).indicator
        (measurableSet_norm_le r).nullMeasurableSet).toLp _ := by
  refine Lp.ext ((coeFn_fourMomentumOperator μ a _).trans ?_)
  filter_upwards [((Lp.memLp (f : Lp E 2 μ)).indicator
      (measurableSet_norm_le r).nullMeasurableSet).coeFn_toLp,
    ((Lp.memLp (fourMomentumOperator μ a f)).indicator
      (measurableSet_norm_le r).nullMeasurableSet).coeFn_toLp,
    coeFn_fourMomentumOperator μ a f] with k hk hk' h
  rw [hk', hk]
  by_cases hS : k ∈ {k : MulAction.orbit (restricted 3) q | ‖(k : Vector 3)‖ ≤ r}
  · rw [Set.indicator_of_mem hS, Set.indicator_of_mem hS, h]
  · rw [Set.indicator_of_notMem hS, Set.indicator_of_notMem hS, _root_.smul_zero]

/-- Applying the four-momentum operator to a state with a momentum cut-off converges in L² to its
action on the original state as the cut-off is lifted. -/
lemma tendsto_fourMomentumOperator_toLp_indicator
    (f : (fourMomentumOperator (E := E) μ a).domain) :
    Tendsto (fun i : ℕ => fourMomentumOperator μ a
      ⟨_, mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm μ a i _
        (toLp_indicator_ae_eq_zero_of_lt_norm ((Lp.memLp (f : Lp E 2 μ)).indicator
          (measurableSet_norm_le i).nullMeasurableSet))⟩) atTop
      (𝓝 (fourMomentumOperator μ a f)) := by
  simp only [fourMomentumOperator_toLp_indicator μ a _ f]
  exact tendsto_toLp_indicator_norm_le _

/-!

## B. The core of states of bounded four-momentum

-/

/-- States of bounded four-momentum form a common core for the components of the
four-momentum. -/
lemma closure_graph_fourMomentumOperator_inter_setOf_ae_eq_zero_of_lt_norm [CompleteSpace E] :
    closure {x : Lp E 2 μ × Lp E 2 μ | x ∈ (fourMomentumOperator (E := E) μ a).graph ∧
      ∃ r : ℝ, ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂μ,
        r < ‖(k : Vector 3)‖ → x.1 k = 0} =
      ((fourMomentumOperator (E := E) μ a).graph : Set (Lp E 2 μ × Lp E 2 μ)) := by
  refine Set.Subset.antisymm (closure_minimal (fun _ hx => hx.1)
    (isSelfAdjoint_fourMomentumOperator μ a).isClosed) ?_
  intro x hx
  obtain ⟨f, rfl⟩ := (LinearPMap.mem_graph_iff' _).1 hx
  refine mem_closure_of_tendsto ((tendsto_toLp_indicator_norm_le (f : Lp E 2 μ)).prodMk_nhds
    (tendsto_fourMomentumOperator_toLp_indicator μ a f))
    (Eventually.of_forall fun i => ⟨?_, i, toLp_indicator_ae_eq_zero_of_lt_norm
      ((Lp.memLp (f : Lp E 2 μ)).indicator (measurableSet_norm_le i).nullMeasurableSet)⟩)
  exact (LinearPMap.mem_graph_iff' _).2 ⟨⟨_,
    mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_norm μ a i _
      (toLp_indicator_ae_eq_zero_of_lt_norm ((Lp.memLp (f : Lp E 2 μ)).indicator
        (measurableSet_norm_le i).nullMeasurableSet))⟩, rfl⟩

end Lorentz.ISL2C
