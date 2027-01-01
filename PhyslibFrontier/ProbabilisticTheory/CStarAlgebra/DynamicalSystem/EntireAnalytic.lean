/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.Complex.CauchyIntegral
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.DynamicalSystem.GaussianSmearing
public import PhyslibFrontier.ProbabilisticTheory.CStarAlgebra.State

/-!
# Entire analytic operators of a C⋆-dynamical system

## i. Overview

In a C⋆-dynamical system an operator `A` evolves in real time `t` to the operator `τ t A`. For a
system with finitely many energy levels the evolution is `e^{itH/ℏ} A e^{-itH/ℏ}`, and the same
formula makes sense at every complex time. For an infinite system this is no longer true for every
operator. An operator is entire analytic for the time evolution if its evolution `t ↦ τ t A`
extends to an analytic function `f` of complex time, defined at every complex time. Its value
`f z` is the operator evolved for the complex time `z`. For `z = iℏβ` it is the evolution in
imaginary time that enters the KMS condition.

The extension `f` is unique, since an analytic function is fixed by its values on the real axis.
Evolving the operator `f z` further in real time `t` gives `f (z + t)`. Evolution in real time
does not change the norm of an operator, so `f` is bounded on every horizontal strip of complex
times.

The entire analytic operators form a ⋆-algebra. Sums, multiples, products and adjoints of
entire analytic operators are entire analytic. So are their evolutions in real and complex time.

In any state, the correlation of an operator with an entire analytic operator evolved in complex
time is bounded on every horizontal strip of complex times.

## ii. Key results

* `CStarDynamicalSystem.IsEntireAnalytic` says that the evolution of an operator extends to an
  analytic function of complex time.
* `CStarDynamicalSystem.eq_of_differentiable` says that this extension is unique.
* `CStarDynamicalSystem.apply_add_ofReal_of_differentiable` says that evolving the operator
  evolved for a complex time `z` further for a real time `t` evolves it for the time `z + t`.
* `CStarDynamicalSystem.isBounded_image_strip_of_differentiable` says that the extension is
  bounded on every horizontal strip of complex times.
* `CStarDynamicalSystem.IsEntireAnalytic.mul` and `CStarDynamicalSystem.IsEntireAnalytic.star`
  say that products and adjoints of entire analytic operators are entire analytic.
* `CStarDynamicalSystem.isBounded_extend_mul_of_differentiable` says that correlations in a state
  with an entire analytic operator evolved in complex time are bounded on every horizontal strip.
* `CStarDynamicalSystem.isBounded_image_strip_inner_gnsStarAlgHom` gives the same bound for
  matrix elements in the GNS space of the state.

* `CStarDynamicalSystem.dense_isEntireAnalytic` gives norm density for every system.

## iii. Table of contents

- A. Entire analytic operators
- B. Evolution in complex time
- C. The ⋆-algebra of entire analytic operators
- D. Correlations in a state
- E. Density of entire analytic operators

## iv. References

* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1, 2nd ed.,
  [§2.5.3, Definition 2.5.20](https://doi.org/10.1007/978-3-662-02520-8_2)
  (entire analytic elements).
  [ref: bratteli_robinson_1]
* O. Bratteli and D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 2, 2nd ed.,
  [§5.3 KMS-States, Def. 5.3.1](https://doi.org/10.1007/978-3-662-03444-6_3) (the KMS condition
  on entire analytic operators). [ref: bratteli_robinson_2]
-/

@[expose] public section

namespace CStarDynamicalSystem

open Complex Filter Topology

variable {𝒜 : Type*} [CStarAlgebra 𝒜] (τ : CStarDynamicalSystem 𝒜)

/-! ## A. Entire analytic operators -/

/-- An operator `A` is entire analytic for the time evolution `τ` if its evolution `t ↦ τ t A` in
real time extends to an analytic function of complex time, defined at every complex time. -/
def IsEntireAnalytic (A : 𝒜) : Prop :=
  ∃ f : ℂ → 𝒜, Differentiable ℂ f ∧ ∀ t : ℝ, f t = τ t A

variable {τ}

/-- The extension of the evolution of an operator to complex times is unique. Two analytic
functions `f` and `g` of complex time that both agree with the evolution of `A` in real time are
equal. -/
lemma eq_of_differentiable {A : 𝒜} {f g : ℂ → 𝒜} (hf : Differentiable ℂ f)
    (hfA : ∀ t : ℝ, f t = τ t A) (hg : Differentiable ℂ g) (hgA : ∀ t : ℝ, g t = τ t A) :
    f = g := by
  have hreal : Tendsto ((↑) : ℝ → ℂ) (𝓝[≠] 0) (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun t ht => ofReal_ne_zero.mpr ht)⟩
  refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun z _ => hf.analyticAt z)
    (fun z _ => hg.analyticAt z) (hreal.frequently (Frequently.of_forall fun t => ?_))
  rw [hfA, hgA]

/-! ## B. Evolution in complex time -/

variable {A : 𝒜} {f : ℂ → 𝒜}

/-- Let `f` extend the evolution of the operator `A` to complex times. Then evolving `f z` for a
further real time `t` gives `f (z + t)`. -/
lemma apply_add_ofReal_of_differentiable (hf : Differentiable ℂ f) (hfA : ∀ t : ℝ, f t = τ t A)
    (z : ℂ) (t : ℝ) : f (z + t) = τ t (f z) := by
  have h := eq_of_differentiable (A := τ t A) (f := fun z => f (z + t))
    (g := fun z => τ t (f z)) (hf.comp (differentiable_id.add_const _))
    (fun s => by rw [← ofReal_add, hfA, apply_add]) (τ.differentiable_apply_comp hf t)
    (fun s => by rw [hfA, apply_comm])
  exact congrFun h z

/-- Let `f` extend the evolution of the operator `A` to complex times. Then the norm of `f z`
depends only on the imaginary part of the complex time `z`. -/
lemma norm_apply_of_differentiable (hf : Differentiable ℂ f) (hfA : ∀ t : ℝ, f t = τ t A)
    (z : ℂ) : ‖f z‖ = ‖f (z.im * I)‖ := by
  conv_lhs => rw [← re_add_im z, add_comm, apply_add_ofReal_of_differentiable hf hfA]
  exact τ.norm_apply _ _

/-- Let `f` extend the evolution of the operator `A` to complex times. Then `f` is bounded on the
strip of complex times whose imaginary part lies between `a` and `b`. -/
lemma isBounded_image_strip_of_differentiable (hf : Differentiable ℂ f)
    (hfA : ∀ t : ℝ, f t = τ t A) (a b : ℝ) :
    Bornology.IsBounded (f '' (im ⁻¹' Set.uIcc a b)) := by
  obtain ⟨C, hC⟩ := isCompact_uIcc.exists_bound_of_continuousOn
    ((hf.continuous.comp (continuous_ofReal.mul continuous_const)).continuousOn (s := Set.uIcc a b))
  refine isBounded_iff_forall_norm_le.mpr ⟨C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  rw [norm_apply_of_differentiable hf hfA]
  exact hC _ hz

/-- The operator `A` evolved for any complex time `w` is again entire analytic. -/
lemma isEntireAnalytic_apply_of_differentiable (hf : Differentiable ℂ f)
    (hfA : ∀ t : ℝ, f t = τ t A) (w : ℂ) : τ.IsEntireAnalytic (f w) :=
  ⟨fun z => f (z + w), hf.comp (differentiable_id.add_const w),
    fun t => by dsimp only; rw [add_comm, apply_add_ofReal_of_differentiable hf hfA]⟩

/-- An entire analytic operator evolved for a real time `t` is again entire analytic. -/
lemma IsEntireAnalytic.apply (h : τ.IsEntireAnalytic A) (t : ℝ) :
    τ.IsEntireAnalytic (τ t A) := by
  obtain ⟨f, hf, hfA⟩ := h
  simpa [hfA] using isEntireAnalytic_apply_of_differentiable hf hfA t

/-! ## C. The ⋆-algebra of entire analytic operators -/

variable (τ) in
/-- The identity operator is entire analytic. -/
lemma isEntireAnalytic_one : τ.IsEntireAnalytic 1 :=
  ⟨fun _ => 1, differentiable_const _, fun t => (map_one (τ t)).symm⟩

variable (τ) in
/-- The zero operator is entire analytic. -/
lemma isEntireAnalytic_zero : τ.IsEntireAnalytic 0 :=
  ⟨fun _ => 0, differentiable_const _, fun t => (map_zero (τ t)).symm⟩

variable {B : 𝒜}

/-- The sum of two entire analytic operators is entire analytic. -/
lemma IsEntireAnalytic.add (hA : τ.IsEntireAnalytic A) (hB : τ.IsEntireAnalytic B) :
    τ.IsEntireAnalytic (A + B) := by
  obtain ⟨f, hf, hfA⟩ := hA
  obtain ⟨g, hg, hgB⟩ := hB
  exact ⟨f + g, hf.add hg, fun t => by simp [hfA, hgB]⟩

/-- A complex multiple of an entire analytic operator is entire analytic. -/
lemma IsEntireAnalytic.smul (hA : τ.IsEntireAnalytic A) (c : ℂ) :
    τ.IsEntireAnalytic (c • A) := by
  obtain ⟨f, hf, hfA⟩ := hA
  exact ⟨c • f, hf.const_smul c, fun t => by simp [hfA]⟩

/-- The product of two entire analytic operators is entire analytic. -/
lemma IsEntireAnalytic.mul (hA : τ.IsEntireAnalytic A) (hB : τ.IsEntireAnalytic B) :
    τ.IsEntireAnalytic (A * B) := by
  obtain ⟨f, hf, hfA⟩ := hA
  obtain ⟨g, hg, hgB⟩ := hB
  exact ⟨fun z => f z * g z, hf.mul hg, fun t => by simp [hfA, hgB]⟩

/-- The adjoint of an entire analytic operator is entire analytic. If `f` extends the evolution
of `A` to complex times, then `z ↦ (f z̄)⋆` extends the evolution of its adjoint. -/
lemma IsEntireAnalytic.star (hA : τ.IsEntireAnalytic A) : τ.IsEntireAnalytic (star A) := by
  obtain ⟨f, hf, hfA⟩ := hA
  exact ⟨fun z => Star.star (f ((starRingEnd ℂ) z)),
    fun z => differentiableAt_star_conj_iff.mpr (hf _),
    fun t => by dsimp only; rw [conj_ofReal, hfA, map_star]⟩

/-! ## D. Correlations in a state -/

open ProbabilisticTheory ComplexOrder in
/-- Let `f` extend the evolution of the operator `B` to complex times. Then for any operator `A`
the correlation `z ↦ ω(A f(z))` in the state `ω` is bounded on the strip of complex times whose
imaginary part lies between `0` and `a`. -/
lemma isBounded_extend_mul_of_differentiable [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : (ofCStarAlgebra 𝒜).State) (A : 𝒜) (hf : Differentiable ℂ f)
    (hfB : ∀ t : ℝ, f t = τ t B) (a : ℝ) :
    Bornology.IsBounded ((fun z => ω.extend (A * f z)) '' (im ⁻¹' Set.uIcc 0 a)) := by
  obtain ⟨C, hC⟩ := PositiveLinearMap.exists_norm_apply_le ω.extend
  obtain ⟨D, hD⟩ :=
    isBounded_iff_forall_norm_le.mp (isBounded_image_strip_of_differentiable hf hfB 0 a)
  refine isBounded_iff_forall_norm_le.mpr ⟨C * (‖A‖ * D), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact (hC _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (hD _ ⟨z, hz, rfl⟩) (norm_nonneg _))) C.2)

open ProbabilisticTheory ComplexOrder
open scoped InnerProductSpace in
/-- The matrix elements in the GNS space of an operator evolved in complex time are bounded on every
horizontal strip. -/
lemma isBounded_image_strip_inner_gnsStarAlgHom [PartialOrder 𝒜] [StarOrderedRing 𝒜]
    (ω : (ofCStarAlgebra 𝒜).State) (hf : Differentiable ℂ f) (hfB : ∀ t : ℝ, f t = τ t B)
    (x : ω.extend.GNS) (a b : ℝ) :
    Bornology.IsBounded ((fun z => ⟪x, ω.extend.gnsStarAlgHom (f z) (ω.extend.toPreGNS 1)⟫_ℂ) ''
      (im ⁻¹' Set.uIcc a b)) := by
  obtain ⟨C, hC⟩ :=
    isBounded_iff_forall_norm_le.mp (isBounded_image_strip_of_differentiable hf hfB a b)
  refine isBounded_iff_forall_norm_le.mpr ⟨‖x‖ * C, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine ((ω.extend.gnsStarAlgHom (f z)).le_opNorm _).trans ?_
  rw [ω.norm_toPreGNS_one, mul_one]
  exact (NonUnitalStarAlgHom.norm_apply_le ω.extend.gnsStarAlgHom _).trans (hC _ ⟨z, hz, rfl⟩)

/-! ## E. Density of entire analytic operators -/

variable (τ)

/-- Gaussian smearing at any nonzero scale gives an entire analytic operator. -/
lemma isEntireAnalytic_gaussianSmearing (A : 𝒜) (ε : ℝ) (hε : ε ≠ 0) (z : ℂ) :
    τ.IsEntireAnalytic (τ.gaussianSmearing A ε z) :=
  ⟨_, τ.differentiable_gaussianSmearing_add_div A ε z, τ.gaussianSmearing_add_div A ε hε z⟩

/-- Every operator can be approximated in norm by entire analytic operators. -/
lemma dense_isEntireAnalytic : Dense {B : 𝒜 | τ.IsEntireAnalytic B} := by
  apply τ.dense_gaussianSmearing.mono
  rintro _ ⟨B, δ, hδ, rfl⟩
  exact τ.isEntireAnalytic_gaussianSmearing B δ hδ 0

end CStarDynamicalSystem
