/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.Calculus.ParametricIntervalIntegral
public import PhyslibFrontier.Mathematics.ForMathlib.LinearPMap
public import PhyslibFrontier.QuantumMechanics.Operators.UnitaryExponential
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsRegular
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Physlib.QuantumMechanics.Operators.Symmetric
/-!

# The generator of a Weyl system

## i. Overview

For a regular Weyl system on a Hilbert space and a phase-space vector `x`, the operators `W(t x)`
form a strongly continuous one-parameter unitary group. Stone's theorem says that such a group is
`W(t x) = e^{itΦ(x)}` for a unique self-adjoint operator `Φ(x)`, the field operator of `x`, and
that `Φ(x)` is recovered by differentiating at `t = 0`:
`Φ(x) ψ = lim_{t → 0} (W(t x) ψ - ψ) / (i t)`, on the states `ψ` for which this limit exists.

We take this limit as the definition of `WeylSystem.generator`. It makes sense for every Weyl
system and needs no functional calculus for unbounded operators, which Physlib does not have yet.
In the Schrödinger representation `Φ(q, p)` is the closure of `q·Q + p·P`, see
`WeylSystem.generator_schrodingerRepresentation`.

We prove self-adjointness and the exponential formula using the evolution equation.

The first steps need no continuity. For every Weyl system, since `W(t x)* = W(-t x)`, the
generator is symmetric, `⟨Φ(x) ψ, φ⟩ = ⟨ψ, Φ(x) φ⟩`, as an observable should be. For an
antisymmetric form the `W(t x)` form a one-parameter group, so they commute with each other. They
map the domain of `Φ(x)` into itself and commute with `Φ(x)`. On that domain `t ↦ W(t x) ψ` solves
the Schrödinger-type equation `d/dt W(t x) ψ = i Φ(x) W(t x) ψ = i W(t x) Φ(x) ψ`.

The other Weyl operators `W(y)` also map the domain of `Φ(x)` into itself. They displace the field
operator by a constant, `Φ(x) W(y) ψ = W(y) (Φ(x) ψ - ω(x, y) ψ)`.

For a regular Weyl system the domain of `Φ(x)` is dense: the time average
`τ⁻¹ ∫₀^τ W(s x) ψ ds` of any state lies in the domain and tends to `ψ` as `τ → 0`.

The same time integrals show that `Φ(x)` is not just symmetric but self-adjoint. Let `χ` be a
state in the domain of the adjoint `Φ(x)†`. Then `∫₀^τ W(s x) Φ(x)† χ ds = (W(τ x) χ - χ) / i`.
Dividing by `τ` and letting `τ → 0` shows that `χ` is already in the domain of `Φ(x)`.

Moreover `Φ(x)` is the only self-adjoint operator that acts as the limit above on its domain. It
is also the closure of its restriction to any dense domain that the `W(s x)` map into itself.

The correlations of quantum field theory are expectation values of products `Φ(x₁) ⋯ Φ(xₙ)`. Such a
product is not defined on every state. It is defined on `ψ` if the expectation value `⟨ψ, W(y) ψ⟩`
is a smooth function of `y`, on every finite-dimensional subspace of phase space.

## ii. Key results

- `WeylSystem.stone` : each one-parameter group `t ↦ W (t • x)` of a regular Weyl system
  is the unitary exponential of a unique self-adjoint operator.
- `WeylSystem.apply_smul_eq_unitaryExponential` : the exponential formula for `W (t • x)`.
- `WeylSystem.generatorGraph` : the pairs `(ψ, φ)` with `(W(t x) ψ - ψ) / (i t) → φ`.
- `WeylSystem.generator` : the generator `Φ(x)` of the one-parameter group `t ↦ W(t x)`.
- `WeylSystem.mem_graph_generator_iff` : `Φ(x) ψ = φ` exactly when
  `(W(t x) ψ - ψ) / (i t) → φ` as `t → 0`.
- `WeylSystem.mem_domain_generator_of_tendsto_inner` : a state is in the domain of `Φ(x)` if the
  overlaps of its difference quotients at two times converge.
- `WeylSystem.generator_isFormalAdjoint` : the generator is symmetric.
- `WeylSystem.generator_le_adjoint` : if its domain is dense, the generator is contained in its
  adjoint.
- `WeylSystem.apply_mem_graph_generator` : a Weyl operator displaces the field operator by a
  constant, `Φ(x) W(y) ψ = W(y) (Φ(x) ψ - ω(x, y) ψ)`.
- `WeylSystem.apply_smul_mem_graph_generator` : `W(s x)` maps the domain of `Φ(x)` into itself and
  commutes with `Φ(x)`.
- `WeylSystem.hasDerivAt_apply_smul_apply` : `d/dt W(t x) ψ = i W(t x) Φ(x) ψ` for `ψ` in the
  domain of `Φ(x)`.
- `WeylSystem.hasDerivAt_apply_smul_apply_zero` : the same at `t = 0`, for any form.
- `WeylSystem.hasDerivAt_inner_apply_apply_smul` : the derivative of the matrix element
  `⟨χ, W(y) W(t x) ψ⟩` at `t = 0`, for `ψ` in the domain of `Φ(x)`.
- `WeylSystem.hasLineDerivAt_apply` : the derivative of `W(z) ψ` in the direction `x` at any point
  `z` of phase space, for `ψ` in the domain of `Φ(x)`.
- `WeylSystem.integral_mem_graph_generator` : for a regular Weyl system,
  `Φ(x) ∫₀^τ W(s x) ψ ds = (W(τ x) ψ - ψ) / i`.
- `WeylSystem.dense_domain_generator` : for a regular Weyl system, the generator has a dense
  domain.
- `WeylSystem.isSelfAdjoint_generator` : Stone's theorem, for a regular Weyl system the generator
  is self-adjoint.
- `WeylSystem.eq_generator_of_isSelfAdjoint_of_le` : the generator is the only self-adjoint operator
  given by the limit `(W(t x) ψ - ψ) / (i t)` on its domain.
- `WeylSystem.mem_graph_generator_of_hasDerivAt_inner` : `Φ(x) ψ = χ` follows from
  `d/dt ⟨φ, W(t x) ψ⟩ = i ⟨φ, W(t x) χ⟩` for a dense set of states `φ`.
- `WeylSystem.closure_eq_generator_of_le` : the generator is the closure of its restriction to a
  dense domain that the `W(s x)` map into itself.
- `WeylSystem.mem_domain_prod_generator_of_contDiff_inner` : products of field operators are defined
  on a state `ψ` for which `⟨ψ, W(y) ψ⟩` is smooth.

## iii. Table of contents

- A. The graph of the generator
- B. The generator
- C. Symmetry of the generator
- D. The generator and the Weyl operators
- E. The domain of the generator of a regular Weyl system is dense
- F. Stone's theorem: the generator of a regular Weyl system is self-adjoint
- G. Recognising the generator on a smaller domain
- H. Products of field operators
- I. The exponential form of Stone’s theorem

## iv. References

* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (Stone's theorem and Theorem VIII.10). [ref: Reed1972]
* B. C. Hall, Quantum Theory for Mathematicians, Theorem 10.15 (Stone's theorem).
  [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, theorem on p. 173 (announcement of Stone's theorem).
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1930-02-15_16_2/page/173>.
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

/-- The generator of the Weyl operators `t ↦ W(t x)` along a phase-space vector `x` sends a state
`ψ` to a state `φ` exactly when `(W(t x) ψ - ψ) / (i t)` tends to `φ` as `t → 0`. -/
lemma mem_graph_generator_iff (ψ φ : H) : (ψ, φ) ∈ (W.generator x).graph ↔
    Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹ • (W (t • x) ψ - ψ)) (𝓝[≠] 0) (𝓝 φ) := by
  rw [graph_generator, mem_generatorGraph_iff]

open scoped InnerProductSpace in
/-- A test for a state `ψ` to lie in the domain of the generator `Φ(x)` of the Weyl operators
`t ↦ W(t x)`, using only overlaps. Suppose the overlap of the difference quotients
`(W(s x) ψ - ψ) / (i s)` and `(W(t x) ψ - ψ) / (i t)` at two times has a limit as `s` and `t` both
tend to `0`. Then `Φ(x) ψ` exists. The squared distance between the two quotients is a combination
of such overlaps and tends to `0`. So the quotients converge, as the Hilbert space is complete.
This lets one find the domain from expectation values alone, as for quasi-free states. -/
lemma mem_domain_generator_of_tendsto_inner {ψ : H} {c : ℂ}
    (h : Tendsto (fun p : ℝ × ℝ => ⟪((p.1 : ℂ) * I)⁻¹ • (W (p.1 • x) ψ - ψ),
      ((p.2 : ℂ) * I)⁻¹ • (W (p.2 • x) ψ - ψ)⟫_ℂ) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 c)) :
    ψ ∈ (W.generator x).domain := by
  set D : ℝ → H := fun t => ((t : ℂ) * I)⁻¹ • (W (t • x) ψ - ψ)
  have hre := RCLike.continuous_re.tendsto c
  have hsq : Tendsto (fun p : ℝ × ℝ => ‖D p.1 - D p.2‖ ^ 2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝 0) := by
    have := ((hre.comp (h.comp (tendsto_fst.prodMk tendsto_fst))).sub
      ((hre.comp h).const_mul 2)).add (hre.comp (h.comp (tendsto_snd.prodMk tendsto_snd)))
    rw [show RCLike.re c - 2 * RCLike.re c + RCLike.re c = 0 by ring] at this
    refine this.congr fun p => ?_
    simp only [Function.comp_def]
    rw [@norm_sub_sq ℂ, ← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  have hcauchy : Cauchy (Filter.map D (𝓝[≠] 0)) := by
    refine cauchy_map_iff.2 ⟨inferInstance, ?_⟩
    rw [tendsto_uniformity_iff_dist_tendsto_zero]
    simpa [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
  obtain ⟨φ, hφ⟩ := CompleteSpace.complete hcauchy
  exact (W.generator x).mem_domain_of_mem_graph ((W.mem_graph_generator_iff x ψ φ).2 hφ)

/-!

## C. Symmetry of the generator

-/

/-- The generator `Φ(x)` of the Weyl operators `t ↦ W(t x)` along a phase-space vector `x` is
symmetric: `⟨Φ(x) ψ, φ⟩ = ⟨ψ, Φ(x) φ⟩` for all states `ψ`, `φ` in its domain. This is the
infinitesimal form of `W(t x)* = W(-t x)`: the difference quotient of `ψ` at `t`, paired with `φ`,
equals `ψ` paired with the difference quotient of `φ` at `-t`. -/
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

/-- Let `Φ(x)` be the generator of the Weyl operators `t ↦ W(t x)` along a phase-space vector `x`.
If its domain is dense, it is contained in its adjoint, `Φ(x) ⊆ Φ(x)†`. Stone's
theorem, `isSelfAdjoint_generator`, says that for a regular Weyl system the two are equal. -/
lemma generator_le_adjoint (hd : Dense ((W.generator x).domain : Set H)) :
    W.generator x ≤ (W.generator x).adjoint :=
  (W.generator_isFormalAdjoint x).le_adjoint hd

/-!

## D. The generator and the Weyl operators

-/

/-- For an antisymmetric form, every Weyl operator `W(y)` maps the domain of the generator `Φ(x)` of
`t ↦ W(t x)` into itself and displaces `Φ(x)` by the constant `-ω(x, y)`. If `Φ(x) ψ = φ` for a
state `ψ`, then `Φ(x) W(y) ψ = W(y) (φ - ω(x, y) ψ)`. -/
lemma apply_mem_graph_generator (hω : ω.IsAlt) (y : V) {ψ φ : H}
    (h : (ψ, φ) ∈ (W.generator x).graph) :
    (W y ψ, W y (φ - (ω x y : ℂ) • ψ)) ∈ (W.generator x).graph := by
  rw [mem_graph_generator_iff] at h ⊢
  have hphase : HasDerivAt (fun t : ℝ => exp (-(I * ω x y) * t)) (-(I * ω x y)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (-(I * ω x y))).cexp
  have hone : Tendsto (fun t : ℝ => exp (-(I * ω x y) * t)) (𝓝[≠] 0) (𝓝 1) := by
    simpa using hphase.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hlim := (hone.smul h).add
    (((hasDerivAt_iff_tendsto_slope_zero.1 hphase).const_smul I⁻¹).smul_const ψ)
  rw [one_smul, smul_eq_mul, mul_neg, inv_mul_cancel_left₀ I_ne_zero, neg_smul,
    ← sub_eq_add_neg] at hlim
  refine (((W y).continuous.tendsto _).comp hlim).congr fun t => ?_
  have hW : W (t • x) (W y ψ) = exp (-(I * ω x y) * t) • W y (W (t • x) ψ) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, apply_mul_apply, apply_mul_apply, smul_apply,
      smul_apply, smul_smul, ← exp_add, add_comm (t • x) y, ← LinearMap.IsAlt.neg hω (t • x) y]
    congr 2
    push_cast [map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  simp only [Function.comp_apply, hW, map_add, map_smul, map_sub, zero_add, ofReal_zero, mul_zero,
    exp_zero, mul_inv, ← ofReal_inv, ← coe_smul, smul_sub, smul_smul, smul_eq_mul]
  module

/-- For an antisymmetric form, a phase-space vector `x` and a real time `s`, the Weyl operator
`W(s x)` maps the domain of the generator `Φ(x)` of `t ↦ W(t x)` into itself and commutes with
`Φ(x)`: if `Φ(x) ψ = φ` then `Φ(x) W(s x) ψ = W(s x) φ`. This holds because the displacement
`-ω(x, s x)` of `Φ(x)` by `W(s x)` vanishes. -/
lemma apply_smul_mem_graph_generator (hω : ω.IsAlt) (s : ℝ) {ψ φ : H}
    (h : (ψ, φ) ∈ (W.generator x).graph) :
    (W (s • x) ψ, W (s • x) φ) ∈ (W.generator x).graph := by
  simpa [hω x] using W.apply_mem_graph_generator x hω (s • x) h

/-- Consider an antisymmetric form, a phase-space vector `x`, and a state `ψ` in the domain of the
generator `Φ(x)` of `t ↦ W(t x)`, with `Φ(x) ψ = φ`. Then the curve `t ↦ W(t x) ψ` is
differentiable with `d/dt W(t x) ψ = i W(t x) φ`. For `W(t x) = e^{itΦ(x)}` this is the equation of
motion `d/dt ψ(t) = i Φ(x) ψ(t)`, the Schrödinger equation with `-Φ(x)` in the role of the
Hamiltonian. -/
lemma hasDerivAt_apply_smul_apply (hω : ω.IsAlt) (s : ℝ) {ψ φ : H}
    (h : (ψ, φ) ∈ (W.generator x).graph) :
    HasDerivAt (fun t : ℝ => W (t • x) ψ) (I • W (s • x) φ) s := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have h' := (W.mem_graph_generator_iff x _ _).1 (W.apply_smul_mem_graph_generator x hω s h)
  refine (h'.const_smul I).congr' (eventually_nhdsWithin_of_forall fun t _ => ?_)
  rw [smul_smul, ← mul_apply_eq_comp, W.apply_smul_mul_apply_smul hω, add_comm t s,
    mul_inv, mul_comm I, mul_assoc, inv_mul_cancel₀ I_ne_zero, mul_one, ← ofReal_inv,
    coe_smul]

/-- Let `ψ` be a state in the domain of the generator `Φ(x)` of `t ↦ W(t x)`, with `Φ(x) ψ = φ`.
Then the curve `t ↦ W(t x) ψ` has the derivative `i φ` at `t = 0`, for any form. -/
lemma hasDerivAt_apply_smul_apply_zero {ψ φ : H} (h : (ψ, φ) ∈ (W.generator x).graph) :
    HasDerivAt (fun t : ℝ => W (t • x) ψ) (I • φ) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  refine (((W.mem_graph_generator_iff x ψ φ).1 h).const_smul I).congr fun t => ?_
  rw [smul_smul, mul_inv, mul_comm I, mul_assoc, inv_mul_cancel₀ I_ne_zero, mul_one, ← ofReal_inv,
    coe_smul]
  simp

open scoped InnerProductSpace in
/-- Let `ψ` be a state in the domain of the field operator `Φ(x)`, with `Φ(x) ψ = φ`. Then the
matrix element `⟨χ, W(y) W(t x) ψ⟩` of Weyl operators has the derivative `i ⟨χ, W(y) φ⟩` at
`t = 0`, for every state `χ`. -/
lemma hasDerivAt_inner_apply_apply_smul (χ : H) (y : V) {ψ φ : H}
    (h : (ψ, φ) ∈ (W.generator x).graph) :
    HasDerivAt (fun t : ℝ => ⟪χ, W y (W (t • x) ψ)⟫_ℂ) (I * ⟪χ, W y φ⟫_ℂ) 0 := by
  simpa [Function.comp_def] using
    ((innerSL ℂ χ ∘L W y).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      (W.hasDerivAt_apply_smul_apply_zero x h)

/-- Let `ψ` be a state in the domain of the generator `Φ(x)` of `t ↦ W(t x)`, with `Φ(x) ψ = φ`.
Then `W(z) ψ` has a derivative in the direction `x` at every point `z` of phase space, equal to
`i W(z) φ + (i ω(z, x) / 2) W(z) ψ`. -/
lemma hasLineDerivAt_apply (z : V) {ψ φ : H} (h : (ψ, φ) ∈ (W.generator x).graph) :
    HasLineDerivAt ℝ (fun y => W y ψ) (I • W z φ + (I * ω z x / 2) • W z ψ) z x := by
  have hphase : HasDerivAt (fun t : ℝ => exp (I * ω z x / 2 * t)) (I * ω z x / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul (I * ω z x / 2)).cexp
  have hW := ((W z).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (W.hasDerivAt_apply_smul_apply_zero x h)
  refine ((hphase.smul hW).congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [Function.comp_apply, ContinuousLinearMap.coe_restrictScalars', Pi.smul_apply']
  rw [← mul_apply_eq_comp, apply_mul_apply, smul_apply, smul_smul, ← exp_add, map_smul,
    smul_eq_mul, ofReal_mul, show I * ω z x / 2 * t + -(I * (t * ω z x)) / 2 = 0 by ring, exp_zero,
    one_smul]

/-!

## E. The domain of the generator of a regular Weyl system is dense

-/

/-- For a regular Weyl system with an antisymmetric form, a phase-space vector `x` and a real time
`τ`, the time integral `∫₀^τ W(s x) ψ ds` of a state `ψ` lies in the domain of the generator `Φ(x)`
of `t ↦ W(t x)`, with `Φ(x) ∫₀^τ W(s x) ψ ds = (W(τ x) ψ - ψ) / i`. This is the integrated form of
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

/-- For a regular Weyl system with an antisymmetric form and a phase-space vector `x`, the domain of
the generator `Φ(x)` of `t ↦ W(t x)` is dense: every state `ψ` is the limit, as `τ → 0`,
of its time averages `τ⁻¹ ∫₀^τ W(s x) ψ ds`, which lie in the domain by
`integral_mem_graph_generator`. A dense domain is the first condition for `Φ(x)` to be
self-adjoint, as Stone's theorem asserts. -/
lemma dense_domain_generator (hω : ω.IsAlt) (hW : W.IsRegular) :
    Dense ((W.generator x).domain : Set H) := by
  intro ψ
  refine mem_closure_of_tendsto (W.tendsto_inv_smul_integral_apply_smul hW x ψ)
    (Eventually.of_forall fun τ => ?_)
  exact Submodule.smul_of_tower_mem _ τ⁻¹
    ((W.generator x).mem_domain_of_mem_graph (W.integral_mem_graph_generator x hω hW ψ τ))

/-- For a regular Weyl system with an antisymmetric form and a phase-space vector `x`, the generator
`Φ(x)` of `t ↦ W(t x)` is contained in its adjoint, `Φ(x) ⊆ Φ(x)†`. -/
lemma generator_le_adjoint_of_isRegular (hω : ω.IsAlt) (hW : W.IsRegular) :
    W.generator x ≤ (W.generator x).adjoint :=
  W.generator_le_adjoint x (W.dense_domain_generator x hω hW)

/-!

## F. Stone's theorem: the generator of a regular Weyl system is self-adjoint

-/

/-- For a regular Weyl system `W` with an antisymmetric form and a phase-space vector `x`, let
`Φ(x)` be the generator of `t ↦ W(t x)`. Every state `χ` in the domain of its adjoint `Φ(x)†`
satisfies `∫₀^τ W(s x) Φ(x)† χ ds = (W(τ x) χ - χ) / i` for every real time `τ`. This is the
relation that `Φ(x)` itself satisfies on its own domain. It follows by pairing `χ` with
`Φ(x) ∫₀^{-τ} W(s x) ψ ds = (W(-τ x) ψ - ψ) / i` for an arbitrary state `ψ`. -/
lemma integral_apply_smul_adjoint_generator (hω : ω.IsAlt) (hW : W.IsRegular)
    (χ : (W.generator x).adjoint.domain) (τ : ℝ) :
    ∫ s in (0 : ℝ)..τ, W (s • x) ((W.generator x).adjoint χ) =
      I⁻¹ • (W (τ • x) (χ : H) - χ) := by
  refine ext_inner_left ℂ fun ψ => ?_
  obtain ⟨u, hu, hΦ⟩ := (LinearPMap.mem_graph_iff _).1
    (W.integral_mem_graph_generator x hω hW ψ (-τ))
  dsimp only at hu hΦ
  have hadj := LinearPMap.adjoint_isFormalAdjoint (W.dense_domain_generator x hω hW) χ u
  rw [W.inner_integral_apply_smul hW, ← inner_conj_symm, ← hu, hadj, hΦ, inner_conj_symm]
  simp [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    inner_apply_eq_inner_apply_neg]

/-- **Stone's theorem** for Weyl systems: for a regular Weyl system `W` with an antisymmetric form
and every phase-space vector `x`, the generator `Φ(x)` of `t ↦ W(t x)` is self-adjoint,
`Φ(x)† = Φ(x)`. So the field operator `Φ(x)` is an observable. The formula
`W(t x) = e^{itΦ(x)}` is understood here as saying that `Φ(x)` is the generator of `t ↦ W(t x)`;
the exponential itself is not defined. Stone announced the theorem in 1930. It is in Section VIII.4
of Reed and Simon, Volume 1.

For the proof, let `χ` be in the domain of `Φ(x)†`. By `integral_apply_smul_adjoint_generator`,
`(W(τ x) χ - χ) / (i τ)` is the time average of `W(s x) Φ(x)† χ` over `s` from `0` to `τ`. This
average tends to `Φ(x)† χ` as `τ → 0`. Hence `χ` is in the domain of `Φ(x)`. -/
lemma isSelfAdjoint_generator (hω : ω.IsAlt) (hW : W.IsRegular) :
    IsSelfAdjoint (W.generator x) := by
  rw [LinearPMap.isSelfAdjoint_def]
  refine le_antisymm (LinearPMap.le_of_le_graph fun u hu => ?_)
    (W.generator_le_adjoint_of_isRegular x hω hW)
  obtain ⟨χ, hχ, hη⟩ := (LinearPMap.mem_graph_iff _).1 hu
  rw [← Prod.mk.eta (p := u), mem_graph_generator_iff, ← hχ, ← hη]
  refine (W.tendsto_inv_smul_integral_apply_smul hW x _).congr fun τ => ?_
  rw [W.integral_apply_smul_adjoint_generator x hω hW, mul_inv, mul_smul, ← ofReal_inv, coe_smul]

/-- For any Weyl system `W` on a Hilbert space, regular or not, and any phase-space vector `x`, the
field operator is unique. A self-adjoint operator `T` with
`T ψ = lim_{t → 0} (W(t x) ψ - ψ) / (i t)` for every state `ψ` in its domain is the generator
`Φ(x)` of `t ↦ W(t x)`. This holds because a self-adjoint operator has no proper symmetric
extension, and `Φ(x)` is symmetric. -/
lemma eq_generator_of_isSelfAdjoint_of_le {T : H →ₗ.[ℂ] H} (hT : IsSelfAdjoint T)
    (h : T ≤ W.generator x) : T = W.generator x := by
  refine le_antisymm h ?_
  have hadj : T.IsFormalAdjoint (W.generator x) := fun ψ φ => by
    rw [h.2 (y := ⟨ψ, h.1 ψ.2⟩) rfl]
    exact W.generator_isFormalAdjoint x ⟨ψ, h.1 ψ.2⟩ φ
  simpa [LinearPMap.isSelfAdjoint_def.1 hT] using hadj.le_adjoint hT.dense_domain

/-!

## G. Recognising the generator on a smaller domain

In practice a field operator is known only on a convenient dense set of states, such as the
Schwartz functions. The two results here show when this determines the generator.

-/

open scoped InnerProductSpace in
/-- For a regular Weyl system and a phase-space vector `x`, let `Φ(x)` be the generator of
`t ↦ W(t x)`. To show `Φ(x) ψ = χ` it is enough to check the equation of motion
`d/dt ⟨φ, W(t x) ψ⟩ = i ⟨φ, W(t x) χ⟩` on the matrix elements with a dense set of states `φ`.
Integrating it gives `∫₀^τ W(s x) χ ds = (W(τ x) ψ - ψ) / i`. Dividing by `τ` and letting `τ → 0`
gives the result. -/
lemma mem_graph_generator_of_hasDerivAt_inner (hW : W.IsRegular) {D : Set H} (hD : Dense D)
    {ψ χ : H} (h : ∀ φ ∈ D, ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => ⟪φ, W (s • x) ψ⟫_ℂ) (I * ⟪φ, W (t • x) χ⟫_ℂ) t) :
    (ψ, χ) ∈ (W.generator x).graph := by
  have hint (τ : ℝ) : ∫ s in (0 : ℝ)..τ, W (s • x) χ = I⁻¹ • (W (τ • x) ψ - ψ) := by
    refine hD.eq_of_inner_right ℂ fun φ hφ => ?_
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h φ hφ t)
      ((continuous_const.mul (continuous_const.inner (hW x χ))).intervalIntegrable 0 τ)
    have hcomm := (innerSL ℂ φ).intervalIntegral_comp_comm
      ((hW x χ).intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
    simp only [innerSL_apply_apply] at hcomm
    rw [intervalIntegral.integral_const_mul, hcomm] at hftc
    rw [inner_smul_right, inner_sub_right, eq_inv_mul_iff_mul_eq₀ I_ne_zero, hftc]
    simp
  rw [mem_graph_generator_iff]
  refine (W.tendsto_inv_smul_integral_apply_smul hW x χ).congr fun τ => ?_
  rw [hint, mul_inv, mul_smul, ← ofReal_inv, coe_smul]

/-- For a regular Weyl system with an antisymmetric form and a phase-space vector `x`, let `Φ(x)`
be the generator of `t ↦ W(t x)`. Let `T` be an operator that agrees with `Φ(x)` on a dense domain
which every `W(s x)` maps into itself. Then the closure of `T` is `Φ(x)`, so no information is lost
by working on the smaller domain (Reed–Simon, Theorem VIII.10).

For the proof, let `χ` be in the domain of `T†`. For `φ` in the domain of `T`,
`d/dt ⟨W(-t x) φ, χ⟩ = i ⟨T W(-t x) φ, χ⟩ = i ⟨φ, W(t x) T† χ⟩`. By
`mem_graph_generator_of_hasDerivAt_inner`, `Φ(x) χ = T† χ`. So `T† = Φ(x)`, and the closure of `T`
is `T†† = Φ(x)† = Φ(x)`. -/
lemma closure_eq_generator_of_le (hω : ω.IsAlt) (hW : W.IsRegular) {T : H →ₗ.[ℂ] H}
    (hT : T.HasDenseDomain) (hle : T ≤ W.generator x)
    (hinv : ∀ s : ℝ, ∀ ψ ∈ T.domain, W (s • x) ψ ∈ T.domain) : T.closure = W.generator x := by
  have hΦ := LinearPMap.isSelfAdjoint_def.1 (W.isSelfAdjoint_generator x hω hW)
  have hsymm : T.IsSymmetric := LinearPMap.IsSymmetric.of_le (W.generator_isFormalAdjoint x) hle
  have hadj : T.adjoint = W.generator x := by
    refine le_antisymm (LinearPMap.le_of_le_graph fun u hu => ?_)
      (by simpa [hΦ] using LinearPMap.adjoint_antitone (.inl hT) hle)
    obtain ⟨χ, hχ, hη⟩ := (LinearPMap.mem_graph_iff _).1 hu
    refine W.mem_graph_generator_of_hasDerivAt_inner x hW hT fun φ hφ t => ?_
    have hgraph := LinearPMap.le_graph_of_le hle (T.mem_graph ⟨φ, hφ⟩)
    have hcomm := (W.generator x).mem_graph_snd_inj
      (W.apply_smul_mem_graph_generator x hω (-t) hgraph)
      (LinearPMap.le_graph_of_le hle (T.mem_graph ⟨_, hinv (-t) φ hφ⟩)) rfl
    have hderiv := ((W.hasDerivAt_apply_smul_apply x hω (-t) hgraph).scomp t
      (hasDerivAt_neg t)).inner ℂ (hasDerivAt_const t u.1)
    have hpair := LinearPMap.adjoint_isFormalAdjoint hT χ ⟨_, hinv (-t) φ hφ⟩
    rw [hχ, hη, ← hcomm] at hpair
    refine (hderiv.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => ?_)
    · rw [inner_zero_right, zero_add, neg_one_smul, inner_neg_left, inner_smul_left,
        ← inner_conj_symm, ← hpair, inner_conj_symm, inner_apply_eq_inner_apply_neg]
      simp
    · simp [inner_apply_eq_inner_apply_neg]
  rw [← (hsymm.isUnbounded_iff_hasDenseDomain.2 hT).adjoint_adjoint_eq_closure, hadj, hΦ]

/-!

## H. Products of field operators

A product `Φ(x₁) ⋯ Φ(xₙ)` of field operators is defined on the states to which the operators can be
applied one after the other. Let `⟨ψ, W(y) ψ⟩` be a smooth function of `y` on every
finite-dimensional subspace of phase space. This function is the characteristic function of the
fields in the state `ψ`, so its derivatives are their moments. The results here show that all
products of field operators are then defined on `ψ`.

-/

open scoped InnerProductSpace in
/-- Let `⟨ψ, W(y) ψ⟩` be smooth in `y` on every finite-dimensional subspace of phase space. Take
the difference quotients of `ψ` at the times `s` and `t` along a phase-space vector `x`. Let `y` be
the combination of the vectors `z` with the coefficients `r`. Then the matrix element of `W(y)`
between the two quotients is a smooth function of `r`, `s` and `t`. It has a smooth extension to
`s = 0` and `t = 0`. -/
lemma exists_contDiff_inner_smul_apply_smul_sub {ψ : H}
    (hψ : ∀ {m : ℕ} (z : Fin m → V),
      ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪ψ, W (∑ i, r i • z i) ψ⟫_ℂ)
    {m : ℕ} (z : Fin m → V) :
    ∃ q : ((Fin m → ℝ) × ℝ) × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) q ∧
      ∀ r, ∀ s ≠ (0 : ℝ), ∀ t ≠ (0 : ℝ), ⟪((s : ℂ) * I)⁻¹ • (W (s • x) ψ - ψ),
        W (∑ i, r i • z i) (((t : ℂ) * I)⁻¹ • (W (t • x) ψ - ψ))⟫_ℂ = q ((r, s), t) := by
  obtain ⟨q₁, hq₁, h₁⟩ :=
    (W.contDiff_inner_apply_smul_apply_apply_smul x hψ z).exists_contDiff_smul_eq_sub
  obtain ⟨q₂, hq₂, h₂⟩ := ContDiff.exists_contDiff_smul_eq_sub
    (f := fun p : ((Fin m → ℝ) × ℝ) × ℝ => q₁ ((p.1.1, p.2), p.1.2)) (by fun_prop)
  refine ⟨fun p => q₂ ((p.1.1, p.2), p.1.2), by fun_prop, fun r s hs t ht => ?_⟩
  have h : (s : ℂ) * t * q₂ ((r, t), s) =
      ⟪W (s • x) ψ - ψ, W (∑ i, r i • z i) (W (t • x) ψ - ψ)⟫_ℂ := by
    have hst := congrArg (t • ·) (h₂ (r, t) s)
    simp only [smul_sub, h₁] at hst
    simp only [zero_smul, apply_zero, one_apply_eq_self, Complex.real_smul] at hst
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right]
    linear_combination hst
  have hs' : (s : ℂ) ≠ 0 := mod_cast hs
  have ht' : (t : ℂ) ≠ 0 := mod_cast ht
  rw [map_smul, inner_smul_left, inner_smul_right, ← h]
  simp only [map_inv₀, map_mul, conj_ofReal, conj_I]
  field_simp
  simp

open scoped InnerProductSpace in
/-- Let `⟨ψ, W(y) ψ⟩` be smooth in `y` on every finite-dimensional subspace of phase space. Then the
field operator `Φ(x)` can be applied to `ψ`, and the state `χ = Φ(x) ψ` has the same property. -/
lemma exists_mem_graph_generator_of_contDiff_inner {ψ : H}
    (hψ : ∀ {m : ℕ} (z : Fin m → V),
      ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪ψ, W (∑ i, r i • z i) ψ⟫_ℂ) :
    ∃ χ, (ψ, χ) ∈ (W.generator x).graph ∧ ∀ {m : ℕ} (z : Fin m → V),
      ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪χ, W (∑ i, r i • z i) χ⟫_ℂ := by
  obtain ⟨q, hq, h⟩ := W.exists_contDiff_inner_smul_apply_smul_sub x hψ (Fin.elim0 : Fin 0 → V)
  have hdom : ψ ∈ (W.generator x).domain := by
    refine W.mem_domain_generator_of_tendsto_inner x (c := q ((0, 0), 0))
      ((((hq.continuous.comp (f := fun p : ℝ × ℝ => (((0 : Fin 0 → ℝ), p.1), p.2))
        (by fun_prop)).tendsto (0, 0)).mono_left ?_).congr' ?_)
    · exact (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds).trans nhds_prod_eq.ge
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      simpa using (h 0 p.1 hp.1 p.2 hp.2).symm
  have hgraph := (W.generator x).mem_graph ⟨ψ, hdom⟩
  refine ⟨_, hgraph, fun z => ?_⟩
  obtain ⟨q, hq, h⟩ := W.exists_contDiff_inner_smul_apply_smul_sub x hψ z
  have hlim := (W.mem_graph_generator_iff x _ _).1 hgraph
  convert hq.comp (f := fun r => ((r, (0 : ℝ)), (0 : ℝ))) (by fun_prop) using 1
  ext r
  exact tendsto_nhds_unique (hlim.inner (((W _).continuous.tendsto _).comp hlim))
    ((((hq.continuous.comp (f := fun t : ℝ => ((r, t), t)) (by fun_prop)).tendsto 0).mono_left
      nhdsWithin_le_nhds).congr' (eventually_nhdsWithin_of_forall fun t ht => (h r t ht t ht).symm))

open scoped InnerProductSpace in
/-- Let `⟨ψ, W(y) ψ⟩` be smooth in `y` on every finite-dimensional subspace of phase space. Then
every product `Φ(x₁) ⋯ Φ(xₙ)` of field operators is defined on `ψ`. No regularity of the Weyl system
is needed. -/
lemma mem_domain_prod_generator_of_contDiff_inner {ψ : H}
    (hψ : ∀ {m : ℕ} (z : Fin m → V),
      ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪ψ, W (∑ i, r i • z i) ψ⟫_ℂ)
    {n : ℕ} (x : Fin n → V) : ψ ∈ (List.ofFn fun i => W.generator (x i)).prod.domain := by
  suffices ∃ χ, (ψ, χ) ∈ (List.ofFn fun i => W.generator (x i)).prod.graph ∧
      ∀ {m : ℕ} (z : Fin m → V),
        ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪χ, W (∑ i, r i • z i) χ⟫_ℂ from
    LinearPMap.mem_domain_of_mem_graph this.choose_spec.1
  induction n with
  | zero => exact ⟨ψ, by simp, hψ⟩
  | succ n ih =>
    obtain ⟨φ, hφ, hφs⟩ := ih fun i => x i.succ
    obtain ⟨χ, hχ, hχs⟩ := W.exists_mem_graph_generator_of_contDiff_inner (x 0) hφs
    rw [List.ofFn_succ, List.prod_cons]
    exact ⟨χ, LinearPMap.mem_graph_mul_iff.2 ⟨φ, hφ, hχ⟩, hχs⟩

/-!

## I. The exponential form of Stone’s theorem

-/

/-- In a regular Weyl system, the field operator for the phase-space vector `x` generates
the one-parameter group of Weyl displacements by real multiples of `x`. -/
lemma isUnitaryExponential_generator (hω : ω.IsAlt) (hW : W.IsRegular) :
    (W.generator x).IsUnitaryExponential (fun t : ℝ => W (t • x)) where
  selfAdjoint := W.isSelfAdjoint_generator x hω hW
  zero := by simp
  add s t := (W.apply_smul_mul_apply_smul hω x s t).symm
  mem_unitary t := W.mem_unitary hω _
  continuous := hW x
  map_graph t ψ := W.apply_smul_mem_graph_generator x hω t ((W.generator x).mem_graph ψ)
  hasDerivAt t ψ := W.hasDerivAt_apply_smul_apply x hω t ((W.generator x).mem_graph ψ)

lemma exists_isUnitaryExponential_generator (hω : ω.IsAlt) (hW : W.IsRegular) :
    ∃ U, (W.generator x).IsUnitaryExponential U :=
  ⟨_, W.isUnitaryExponential_generator x hω hW⟩

/-- In a regular Weyl system, the displacement by `t • x` is the unitary exponential at
parameter `t` of the field operator for the phase-space vector `x`. -/
lemma apply_smul_eq_unitaryExponential (hω : ω.IsAlt) (hW : W.IsRegular) (t : ℝ) :
    W (t • x) = (W.generator x).unitaryExponential
      (W.exists_isUnitaryExponential_generator x hω hW) t :=
  congrFun ((W.isUnitaryExponential_generator x hω hW).eq_unitaryExponential _) t

/-- In a regular Weyl system, the one-parameter group of Weyl displacements along a fixed
phase-space vector is the unitary exponential of a unique self-adjoint observable. -/
lemma stone (hω : ω.IsAlt) (hW : W.IsRegular) :
    ∃! A : H →ₗ.[ℂ] H, A.IsUnitaryExponential (fun t : ℝ => W (t • x)) := by
  refine ⟨_, W.isUnitaryExponential_generator x hω hW, fun A hA => ?_⟩
  apply W.eq_generator_of_isSelfAdjoint_of_le x hA.selfAdjoint
  refine LinearPMap.le_of_le_graph fun u hu => ?_
  obtain ⟨ψ, hψ, hφ⟩ := (LinearPMap.mem_graph_iff _).mp hu
  rw [← Prod.mk.eta (p := u), ← hψ, ← hφ]
  refine W.mem_graph_generator_of_hasDerivAt_inner x hW dense_univ fun φ _ t => ?_
  simpa [Function.comp_def] using (innerSL ℂ φ).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivAt t
    (hA.hasDerivAt t ψ)

end WeylSystem

end QuantumMechanics
