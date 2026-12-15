/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsRegular
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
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

The first steps towards Stone's theorem need no continuity. For every Weyl system, since
`W(t x)* = W(-t x)`, the generator is symmetric, `⟨Φ(x) ψ, φ⟩ = ⟨ψ, Φ(x) φ⟩`, as an observable
should be. For an antisymmetric form the `W(t x)` form a one-parameter group, so they commute with
each other: they map the domain of `Φ(x)` into itself and commute with `Φ(x)`, and on that domain
`t ↦ W(t x) ψ` solves the Schrödinger-type equation
`d/dt W(t x) ψ = i Φ(x) W(t x) ψ = i W(t x) Φ(x) ψ`.

For a regular Weyl system the domain of `Φ(x)` is dense: the time average
`τ⁻¹ ∫₀^τ W(s x) ψ ds` of any state lies in the domain and tends to `ψ` as `τ → 0`. What is left
for Stone's theorem is that `Φ(x)` is not just symmetric but self-adjoint.

## ii. Key results

- `WeylSystem.generatorGraph` : the pairs `(ψ, φ)` with `(W(t x) ψ - ψ) / (i t) → φ`.
- `WeylSystem.generator` : the generator `Φ(x)` of the one-parameter group `t ↦ W(t x)`.
- `WeylSystem.mem_graph_generator_iff` : `Φ(x) ψ = φ` exactly when
  `(W(t x) ψ - ψ) / (i t) → φ` as `t → 0`.
- `WeylSystem.generator_isFormalAdjoint` : the generator is symmetric.
- `WeylSystem.generator_le_adjoint` : if its domain is dense, the generator is contained in its
  adjoint.
- `WeylSystem.apply_smul_mem_graph_generator` : `W(s x)` maps the domain of `Φ(x)` into itself and
  commutes with `Φ(x)`.
- `WeylSystem.hasDerivAt_apply_smul_apply` : `d/dt W(t x) ψ = i W(t x) Φ(x) ψ` for `ψ` in the
  domain of `Φ(x)`.
- `WeylSystem.integral_mem_graph_generator` : for a regular Weyl system,
  `Φ(x) ∫₀^τ W(s x) ψ ds = (W(τ x) ψ - ψ) / i`.
- `WeylSystem.dense_domain_generator` : for a regular Weyl system, the generator has a dense
  domain.

## iii. Table of contents

- A. The graph of the generator
- B. The generator
- C. Symmetry of the generator
- D. The generator commutes with the Weyl operators along its direction
- E. The domain of the generator of a regular Weyl system is dense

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

/-!

## C. Symmetry of the generator

-/

/-- The generator is symmetric: `⟨Φ(x) ψ, φ⟩ = ⟨ψ, Φ(x) φ⟩` for all states `ψ`, `φ` in its
domain. This is the infinitesimal form of `W(t x)* = W(-t x)`: the difference quotient of `ψ` at
`t`, paired with `φ`, equals `ψ` paired with the difference quotient of `φ` at `-t`. -/
lemma generator_isFormalAdjoint : (W.generator x).IsFormalAdjoint (W.generator x) := by
  intro ψ φ
  have hψ := (W.mem_graph_generator_iff x ψ _).1 ((W.generator x).mem_graph ψ)
  have hφ := (W.mem_graph_generator_iff x φ _).1 ((W.generator x).mem_graph φ)
  have hneg : Tendsto (fun t : ℝ => -t) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using
      (continuous_neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => neg_ne_zero.2 ht⟩
  refine tendsto_nhds_unique (hψ.inner tendsto_const_nhds)
    ((tendsto_const_nhds.inner (hφ.comp hneg)).congr fun t => ?_)
  simp [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_apply_eq_inner_apply_neg]

/-- If the generator has a dense domain, it is contained in its adjoint, `Φ(x) ⊆ Φ(x)†`. Stone's
theorem says that for a regular Weyl system the two are equal. -/
lemma generator_le_adjoint (hd : Dense ((W.generator x).domain : Set H)) :
    W.generator x ≤ (W.generator x).adjoint :=
  (W.generator_isFormalAdjoint x).le_adjoint hd

/-!

## D. The generator commutes with the Weyl operators along its direction

-/

/-- For an antisymmetric form, `W(s x)` maps the domain of the generator `Φ(x)` into itself and
commutes with it: if `Φ(x) ψ = φ` then `Φ(x) W(s x) ψ = W(s x) φ`. This holds because `W(s x)`
commutes with every `W(t x)` and is continuous. -/
lemma apply_smul_mem_graph_generator (hω : ω.IsAlt) (s : ℝ) {ψ φ : H}
    (h : (ψ, φ) ∈ (W.generator x).graph) :
    (W (s • x) ψ, W (s • x) φ) ∈ (W.generator x).graph := by
  rw [mem_graph_generator_iff] at h ⊢
  refine (((W (s • x)).continuous.tendsto φ).comp h).congr fun t => ?_
  simp only [Function.comp_apply, map_smul, map_sub]
  rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
    W.apply_smul_mul_apply_smul hω, W.apply_smul_mul_apply_smul hω, add_comm]

/-- For an antisymmetric form and a state `ψ` in the domain of the generator, with
`Φ(x) ψ = φ`, the curve `t ↦ W(t x) ψ` is differentiable with
`d/dt W(t x) ψ = i W(t x) φ`. For `W(t x) = e^{itΦ(x)}` this is the equation of motion
`d/dt ψ(t) = i Φ(x) ψ(t)`, the Schrödinger equation with `-Φ(x)` in the role of the Hamiltonian. -/
lemma hasDerivAt_apply_smul_apply (hω : ω.IsAlt) (s : ℝ) {ψ φ : H}
    (h : (ψ, φ) ∈ (W.generator x).graph) :
    HasDerivAt (fun t : ℝ => W (t • x) ψ) (I • W (s • x) φ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h' := (W.mem_graph_generator_iff x _ _).1 (W.apply_smul_mem_graph_generator x hω s h)
  refine (h'.const_smul I).congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
  rw [smul_smul, ← mul_apply_eq_comp, W.apply_smul_mul_apply_smul hω, add_comm t s,
    mul_inv, mul_comm I, mul_assoc, inv_mul_cancel₀ I_ne_zero, mul_one, ← ofReal_inv,
    coe_smul]

/-!

## E. The domain of the generator of a regular Weyl system is dense

-/

/-- For a regular Weyl system and an antisymmetric form, the time integral
`∫₀^τ W(s x) ψ ds` of a state `ψ` along the one-parameter group lies in the domain of the
generator, with `Φ(x) ∫₀^τ W(s x) ψ ds = (W(τ x) ψ - ψ) / i`. This is the integrated form of
`d/ds W(s x) ψ = i Φ(x) W(s x) ψ`, and it holds for every state `ψ`, whether or not `ψ` is itself
in the domain. -/
lemma integral_mem_graph_generator (hω : ω.IsAlt) (hW : W.IsRegular) (ψ : H) (τ : ℝ) :
    (∫ s in (0 : ℝ)..τ, W (s • x) ψ, I⁻¹ • (W (τ • x) ψ - ψ)) ∈ (W.generator x).graph := by
  have hc := hW x ψ
  have hF (u : ℝ) := (hc.integral_hasStrictDerivAt 0 u).hasDerivAt
  have hint (a b : ℝ) := hc.intervalIntegrable (μ := MeasureTheory.volume) a b
  have hshift (t : ℝ) : W (t • x) (∫ s in (0 : ℝ)..τ, W (s • x) ψ) =
      (∫ s in (0 : ℝ)..τ + t, W (s • x) ψ) - ∫ s in (0 : ℝ)..0 + t, W (s • x) ψ := by
    rw [← (W (t • x)).intervalIntegral_comp_comm (hint 0 τ),
      intervalIntegral.integral_interval_sub_left (hint 0 (τ + t)) (hint 0 (0 + t))]
    simp_rw [← mul_apply_eq_comp, W.apply_smul_mul_apply_smul hω]
    rw [intervalIntegral.integral_comp_add_left (fun s => W (s • x) ψ) t]
    simp [add_comm]
  rw [mem_graph_generator_iff]
  have hlim := (((hasDerivAt_iff_tendsto_slope_zero.1 (hF τ)).sub
    (hasDerivAt_iff_tendsto_slope_zero.1 (hF 0))).const_smul I⁻¹)
  simp only [zero_smul, apply_zero, one_apply_eq_self] at hlim
  refine hlim.congr fun t => ?_
  rw [hshift t, mul_inv, mul_smul, ← smul_sub, ← ofReal_inv, coe_smul]
  simp only [zero_add, intervalIntegral.integral_same, sub_zero]
  rw [smul_comm I⁻¹ t⁻¹]
  abel_nf

/-- For a regular Weyl system and an antisymmetric form, the domain of the generator `Φ(x)` is
dense: every state `ψ` is the limit, as `τ → 0`, of its time averages
`τ⁻¹ ∫₀^τ W(s x) ψ ds`, which lie in the domain by `integral_mem_graph_generator`. A dense
domain is the first condition for `Φ(x)` to be self-adjoint, as Stone's theorem asserts. -/
lemma dense_domain_generator (hω : ω.IsAlt) (hW : W.IsRegular) :
    Dense ((W.generator x).domain : Set H) := by
  intro ψ
  have h := hasDerivAt_iff_tendsto_slope_zero.1
    ((hW x ψ).integral_hasStrictDerivAt 0 0).hasDerivAt
  simp only [zero_add, intervalIntegral.integral_same, sub_zero, zero_smul, apply_zero,
    one_apply_eq_self] at h
  refine mem_closure_of_tendsto h (Eventually.of_forall fun τ => ?_)
  exact Submodule.smul_of_tower_mem _ τ⁻¹
    ((W.generator x).mem_domain_of_mem_graph (W.integral_mem_graph_generator x hω hW ψ τ))

/-- For a regular Weyl system and an antisymmetric form, the generator is contained in its
adjoint, `Φ(x) ⊆ Φ(x)†`. -/
lemma generator_le_adjoint_of_isRegular (hω : ω.IsAlt) (hW : W.IsRegular) :
    W.generator x ≤ (W.generator x).adjoint :=
  W.generator_le_adjoint x (W.dense_domain_generator x hω hW)

end WeylSystem

end QuantumMechanics
