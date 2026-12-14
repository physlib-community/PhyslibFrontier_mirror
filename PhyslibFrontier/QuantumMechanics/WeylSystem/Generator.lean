/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
/-!

# The generator of a Weyl system

## i. Overview

For a regular Weyl system on a Hilbert space and a phase-space vector `x`, the operators `W(t x)`
form a strongly continuous one-parameter unitary group. Stone's theorem, not yet proved here, says
that such a group is `W(t x) = e^{itΦ(x)}` for a unique self-adjoint operator `Φ(x)`, the field
operator of `x`, and that `Φ(x)` is recovered by differentiating at `t = 0`:
`Φ(x) ψ = lim_{t → 0} (W(t x) ψ - ψ) / (i t)`, on the states `ψ` for which this limit exists.

We take this limit as the definition of `WeylSystem.generator`. It makes sense for every Weyl
system and needs no functional calculus for unbounded operators, which Physlib does not have yet.
In the Schrödinger representation `Φ(q, p)` should be the closure of `q·Q + p·P`; this is not
proved yet.

## ii. Key results

- `WeylSystem.generatorGraph` : the pairs `(ψ, φ)` with `(W(t x) ψ - ψ) / (i t) → φ`.
- `WeylSystem.generator` : the generator `Φ(x)` of the one-parameter group `t ↦ W(t x)`.
- `WeylSystem.mem_graph_generator_iff` : `Φ(x) ψ = φ` exactly when
  `(W(t x) ψ - ψ) / (i t) → φ` as `t → 0`.

## iii. Table of contents

- A. The graph of the generator
- B. The generator

## iv. References

* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (Stone's theorem). [ref: Reed1972]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 10. [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, https://doi.org/10.1073/pnas.16.2.172
  [ref: stone_1930]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex Filter Topology

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (W : WeylSystem ω (H →L[ℂ] H)) (x : V)

/-!

## A. The graph of the generator

-/

/-- The graph of the generator of the one-parameter group of Weyl operators `t ↦ W(t x)` along
the phase-space vector `x`: the pairs of states `(ψ, φ)` such that `(W(t x) ψ - ψ) / (i t)` tends
to `φ` as `t → 0`. -/
def generatorGraph : Submodule ℂ (H × H) where
  carrier := {u | Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹ • (W (t • x) u.1 - u.1))
    (𝓝[≠] 0) (𝓝 u.2)}
  add_mem' {u v} hu hv := by
    refine (Tendsto.add hu hv).congr fun t => ?_
    simp only [Prod.fst_add, map_add, ← smul_add]
    abel_nf
  zero_mem' := by simp
  smul_mem' c u hu := by
    refine (hu.const_smul c).congr fun t => ?_
    simp [smul_sub, smul_comm c]

lemma mem_generatorGraph_iff (u : H × H) : u ∈ W.generatorGraph x ↔
    Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹ • (W (t • x) u.1 - u.1)) (𝓝[≠] 0) (𝓝 u.2) :=
  Iff.rfl

/-- The graph of the generator is the graph of a function: the zero state is only paired with
the zero state. -/
lemma eq_zero_of_mem_generatorGraph (u : H × H) (hu : u ∈ W.generatorGraph x)
    (h0 : u.1 = 0) : u.2 = 0 := by
  rw [mem_generatorGraph_iff, h0] at hu
  simp only [map_zero, sub_zero, smul_zero] at hu
  exact tendsto_nhds_unique hu tendsto_const_nhds

/-!

## B. The generator

-/

/-- The generator `Φ(x)` of the one-parameter group of Weyl operators `t ↦ W(t x)` along the
phase-space vector `x`, as an operator on the Hilbert space defined on the states where the limit
`Φ(x) ψ = lim_{t → 0} (W(t x) ψ - ψ) / (i t)` exists. This is the field operator in the convention
`W(t x) = e^{itΦ(x)}`. -/
noncomputable def generator : H →ₗ.[ℂ] H :=
  (W.generatorGraph x).toLinearPMap

lemma graph_generator : (W.generator x).graph = W.generatorGraph x :=
  Submodule.toLinearPMap_graph_eq _ fun u hu h0 => W.eq_zero_of_mem_generatorGraph x u hu h0

/-- The generator sends `ψ` to `φ` exactly when `(W(t x) ψ - ψ) / (i t)` tends to `φ`
as `t → 0`. -/
lemma mem_graph_generator_iff (ψ φ : H) : (ψ, φ) ∈ (W.generator x).graph ↔
    Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹ • (W (t • x) ψ - ψ)) (𝓝[≠] 0) (𝓝 φ) := by
  rw [graph_generator, mem_generatorGraph_iff]

end WeylSystem

end QuantumMechanics
