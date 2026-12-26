/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
/-!

# Regular Weyl systems

## i. Overview

For a Weyl system on a Hilbert space and a phase-space vector `x`, the unitary operators `W(t x)`,
`t ∈ ℝ`, form a one-parameter group. The Weyl system is regular if each of these groups is strongly
continuous, i.e. `W(t x) ψ` depends continuously on `t` for every state `ψ`. Regularity is what
allows one to recover field operators from the Weyl operators: by Stone's theorem a strongly
continuous unitary group is `W(t x) = e^{itΦ(x)}` for a self-adjoint field operator `Φ(x)`.
Representations that are not regular, such as the one on `ℓ²(V)` by translations, have no field
operators.

## ii. Key results

- `WeylSystem.IsRegular` : the condition that each one-parameter group `t ↦ W(t x)` on a Hilbert
  space is strongly continuous.
- `WeylSystem.continuous_apply_smul_apply_of_continuous_inner` : for unitary Weyl operators,
  continuity of the matrix elements `⟨φ, W(t x) ψ⟩` in `t` already gives strong continuity.
- `WeylSystem.isRegular_of_denseRange_linearCombination` : a Weyl system with a cyclic state `Ω`
  is regular if each `t ↦ W(t x) Ω` is continuous.
- `WeylSystem.tendsto_inv_smul_integral_apply_smul` : the time averages `τ⁻¹ ∫₀^τ W(s x) ψ ds` of a
  state `ψ` tend to `ψ` as `τ → 0`.
- `WeylSystem.inner_integral_apply_smul` : time integrals of the Weyl operators move across the
  inner product with time reversed.
- `WeylSystem.IsRegular.continuous_apply` : on a finite-dimensional phase space, `W(x) ψ` depends
  continuously on the phase-space vector `x`.

## iii. Table of contents

- A. Regularity
- B. Criteria for regularity
- C. Time integrals of the Weyl operators
- D. Continuity on phase space

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.1 (regular representations, those with every group `t ↦ W(t x)` strongly
  continuous), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS1.
  [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operators of a regular representation, defined with Stone's
  theorem), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]
* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (strongly continuous one-parameter unitary groups and Stone's theorem).
  [ref: Reed1972]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, theorem on p. 173 (announcement of Stone's theorem).
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1930-02-15_16_2/page/173>.
  [ref: stone_1930]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Regularity

-/

/-- A Weyl system on a Hilbert space is regular if, for every phase-space vector `x` and every
state `ψ`, the vector `W(t x) ψ` depends continuously on the real parameter `t`, i.e. each
one-parameter group `t ↦ W(t x)` is strongly continuous. This is the definition in Dereziński's
Section 3.1. -/
def IsRegular (W : WeylSystem ω (H →L[ℂ] H)) : Prop :=
  ∀ (x : V) (ψ : H), Continuous fun t : ℝ => W (t • x) ψ

/-- A regular Weyl system stays regular in other linear coordinates on phase space. -/
lemma IsRegular.comp {V' : Type*} [AddCommGroup V'] [Module ℝ V'] {ω' : LinearMap.BilinForm ℝ V'}
    {W : WeylSystem ω (H →L[ℂ] H)} (hW : W.IsRegular) (f : V' →ₗ[ℝ] V)
    (hf : ∀ x y, ω (f x) (f y) = ω' x y) : (W.comp f hf).IsRegular :=
  fun x ψ => by simpa using hW (f x) ψ

/-!

## B. Criteria for regularity

-/

open Filter Topology in
/-- For an antisymmetric form, if every matrix element `⟨φ, W(t x) ψ⟩` depends continuously on
`t`, then so does the state `W(t x) ψ` itself. Since `W(t x)` is unitary,
`‖W(t x) ψ - W(s x) ψ‖² = 2‖ψ‖² - 2 Re ⟨W(s x) ψ, W(t x) ψ⟩`, which tends to `0` as `t → s`.
So to show that a Weyl system is regular it is enough to check its matrix elements, which are
often easier to compute. -/
lemma continuous_apply_smul_apply_of_continuous_inner (W : WeylSystem ω (H →L[ℂ] H))
    (hω : ω.IsAlt) (x : V) (ψ : H) (h : ∀ φ, Continuous fun t : ℝ => ⟪φ, W (t • x) ψ⟫_ℂ) :
    Continuous fun t : ℝ => W (t • x) ψ := by
  have hnorm (t : ℝ) : ‖W (t • x) ψ‖ = ‖ψ‖ := W.norm_apply_apply hω _ ψ
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hsq : Tendsto (fun t : ℝ => ‖W (t • x) ψ - W (s • x) ψ‖ ^ 2) (𝓝 s) (𝓝 0) := by
    have hre : Continuous fun t : ℝ => RCLike.re ⟪W (t • x) ψ, W (s • x) ψ⟫_ℂ := by
      refine (RCLike.continuous_re.comp (h (W (s • x) ψ))).congr fun t => ?_
      rw [Function.comp_apply, ← inner_conj_symm, RCLike.conj_re]
    have := (hre.tendsto s).const_mul 2 |>.const_sub (‖ψ‖ ^ 2) |>.add_const (‖ψ‖ ^ 2)
    simp only [inner_self_eq_norm_sq, hnorm] at this
    simp only [@norm_sub_sq ℂ, hnorm]
    convert this using 2
    ring
  simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt

/-- For an antisymmetric form, a Weyl system with a cyclic state `Ω` is regular as soon as the
state `W(t x) Ω` depends continuously on `t` for every phase-space vector `x`. Cyclic means that
the superpositions `∑_y c_y W(y) Ω`, with finitely many nonzero complex coefficients `c_y`, are
dense. The Weyl relations give `W(t x) W(y) Ω = e^{-itω(x, y)} W(y) W(t x) Ω`, so each `W(y) Ω`
moves continuously too. Since the Weyl operators are unitary, continuity then passes to the
limits of these superpositions, which are all states. -/
lemma isRegular_of_denseRange_linearCombination (W : WeylSystem ω (H →L[ℂ] H)) (hω : ω.IsAlt)
    {Ω : H} (hΩ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ω))
    (h : ∀ x, Continuous fun t : ℝ => W (t • x) Ω) : W.IsRegular := by
  intro x ψ
  have hclosed : IsClosed {ψ : H | Continuous fun t : ℝ => W (t • x) ψ} := by
    refine isClosed_of_closure_subset fun ψ hψ =>
      continuous_of_uniform_approx_of_continuous fun u hu => ?_
    obtain ⟨ε, hε, hεu⟩ := Metric.mem_uniformity_dist.1 hu
    obtain ⟨φ, hφ, hdist⟩ := Metric.mem_closure_iff.1 hψ ε hε
    refine ⟨fun t => W (t • x) φ, hφ, fun t => hεu ?_⟩
    rwa [dist_eq_norm, ← map_sub, W.norm_apply_apply hω, ← dist_eq_norm]
  refine hΩ.induction_on (p := fun ψ => Continuous fun t : ℝ => W (t • x) ψ) ψ hclosed fun c => ?_
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  refine continuous_finsetSum _ fun y _ => Continuous.const_smul ?_ (c y)
  have hphase : Continuous fun t : ℝ =>
      Complex.exp (-(Complex.I * ω (t • x) y) / 2 + Complex.I * ω y (t • x) / 2) := by
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  refine (hphase.smul ((W y).continuous.comp (h x))).congr fun t => ?_
  rw [Pi.smul_apply', Function.comp_apply, ← mul_apply_eq_comp, ← mul_apply_eq_comp,
    apply_mul_apply, apply_mul_apply, smul_apply, smul_apply, smul_smul, ← Complex.exp_add,
    add_comm y]
  congr 2
  ring

/-!

## C. Time integrals of the Weyl operators

For a regular Weyl system the curve `s ↦ W(s x) ψ` is continuous, so it can be integrated over a
time interval.

-/

open Filter Topology in
/-- For a regular Weyl system, the time averages of a state `ψ` tend to `ψ` itself: for every
phase-space vector `x`, `τ⁻¹ ∫₀^τ W(s x) ψ ds → ψ` as the averaging time `τ` tends to `0`. -/
lemma tendsto_inv_smul_integral_apply_smul (W : WeylSystem ω (H →L[ℂ] H)) (hW : W.IsRegular)
    (x : V) (ψ : H) :
    Tendsto (fun τ : ℝ => τ⁻¹ • ∫ s in (0 : ℝ)..τ, W (s • x) ψ) (𝓝[≠] 0) (𝓝 ψ) := by
  simpa using hasDerivAt_iff_tendsto_slope_zero.1
    ((hW x ψ).integral_hasStrictDerivAt 0 0).hasDerivAt

/-- For a regular Weyl system, the time integral of the Weyl operators moves across the inner
product with the direction of time reversed. For all states `ψ` and `φ`, every phase-space vector
`x` and every time `τ`, `⟨ψ, ∫₀^τ W(s x) φ ds⟩ = -⟨∫₀^{-τ} W(s x) ψ ds, φ⟩`. This is the integrated
form of `W(s x)* = W(-s x)`. -/
lemma inner_integral_apply_smul (W : WeylSystem ω (H →L[ℂ] H)) (hW : W.IsRegular) (x : V)
    (ψ φ : H) (τ : ℝ) :
    ⟪ψ, ∫ s in (0 : ℝ)..τ, W (s • x) φ⟫_ℂ = -⟪∫ s in (0 : ℝ)..-τ, W (s • x) ψ, φ⟫_ℂ := by
  have hflip : ∫ s in (0 : ℝ)..-τ, W (s • x) ψ = -∫ s in (0 : ℝ)..τ, W (-(s • x)) ψ := by
    simp_rw [← neg_smul]
    rw [intervalIntegral.integral_comp_neg (fun s => W (s • x) ψ), neg_zero,
      intervalIntegral.integral_symm]
  have hφ := (innerSL ℂ ψ).intervalIntegral_comp_comm
    ((hW x φ).intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
  have hψ := (innerSL ℂ φ).intervalIntegral_comp_comm (f := fun s : ℝ => W (-(s • x)) ψ)
    (by simpa using (hW (-x) ψ).intervalIntegrable (μ := MeasureTheory.volume) 0 τ)
  simp only [innerSL_apply_apply] at hφ hψ
  rw [hflip, inner_neg_left, neg_neg, ← inner_conj_symm (∫ s in (0 : ℝ)..τ, W (-(s • x)) ψ),
    ← hφ, ← hψ, ← intervalIntegral.intervalIntegral_conj]
  refine intervalIntegral.integral_congr fun s _ => ?_
  simp only [inner_conj_symm]
  rw [inner_apply_eq_inner_apply_neg, neg_neg]

/-!

## D. Continuity on phase space

Regularity is continuity along each line through the origin of phase space. On a finite-dimensional
phase space this already gives continuity in all directions together.

-/

/-- For a regular Weyl system `W` with an antisymmetric form and a fixed phase-space vector `x`,
`W(t x) ψ` stays continuous when the time `t` and the state `ψ` both depend continuously on a
parameter `a`. This holds because Weyl operators preserve norms. -/
lemma IsRegular.continuous_apply_smul_apply {X : Type*} [TopologicalSpace X]
    {W : WeylSystem ω (H →L[ℂ] H)} (hW : W.IsRegular) (hω : ω.IsAlt) (x : V) {t : X → ℝ}
    (ht : Continuous t) {ψ : X → H} (hψ : Continuous ψ) :
    Continuous fun a => W (t a • x) (ψ a) := by
  refine continuous_iff_continuousAt.2 fun a => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ := tendsto_iff_norm_sub_tendsto_zero.1 (hψ.tendsto a)
  have h₂ := tendsto_iff_norm_sub_tendsto_zero.1 (((hW x (ψ a)).comp ht).tendsto a)
  refine squeeze_zero (fun _ => norm_nonneg _) (fun b => ?_) (by simpa using h₁.add h₂)
  have h := norm_add_le (W (t b • x) (ψ b - ψ a)) (W (t b • x) (ψ a) - W (t a • x) (ψ a))
  rwa [W.norm_apply_apply hω, map_sub, sub_add_sub_cancel] at h

open Complex in
/-- For a regular Weyl system `W` on a finite-dimensional phase space with an antisymmetric form,
`W(x) ψ` depends continuously on the phase-space vector `x`, for every state `ψ`. Let `b₁, …, b_k`
be a basis of phase space and `t₁, …, t_k` the coordinates of `x` in it. The Weyl relations write
`W(x) = W(t₁ b₁ + … + t_k b_k)` as a continuous phase times the product of the operators
`W(tᵢ bᵢ)`. -/
lemma IsRegular.continuous_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {ω : LinearMap.BilinForm ℝ E} {W : WeylSystem ω (H →L[ℂ] H)}
    (hW : W.IsRegular) (hω : ω.IsAlt) (ψ : H) : Continuous fun x => W x ψ := by
  let b := Module.finBasis ℝ E
  have hb (i) : Continuous fun x => b.repr x i :=
    (b.coord i).continuous_of_finiteDimensional
  have h (s : Finset (Fin (Module.finrank ℝ E))) :
      Continuous fun x => W (∑ i ∈ s, b.repr x i • b i) ψ := by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons i s hi ih =>
      have hphase : Continuous fun x =>
          exp (I * ω (b.repr x i • b i) (∑ j ∈ s, b.repr x j • b j) / 2) := by
        simp only [map_smul, map_sum, LinearMap.smul_apply, smul_eq_mul]
        fun_prop
      refine (hphase.smul (hW.continuous_apply_smul_apply hω (b i) (hb i) ih)).congr fun x => ?_
      rw [Pi.smul_apply', Finset.sum_cons, ← mul_apply_eq_comp, apply_mul_apply, smul_apply,
        smul_smul, ← exp_add]
      simp [neg_div]
  simpa [b.sum_repr] using h Finset.univ

end WeylSystem

end QuantumMechanics
