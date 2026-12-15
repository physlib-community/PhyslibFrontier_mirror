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
- `WeylSystem.tendsto_inv_smul_integral_apply_smul` : the time averages `τ⁻¹ ∫₀^τ W(s x) ψ ds` of a
  state `ψ` tend to `ψ` as `τ → 0`.
- `WeylSystem.inner_integral_apply_smul` : time integrals of the Weyl operators move across the
  inner product with time reversed.

## iii. Table of contents

- A. Regularity
- B. Regularity from continuous matrix elements
- C. Time integrals of the Weyl operators

## iv. References

* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4. [ref: Reed1972]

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
one-parameter group `t ↦ W(t x)` is strongly continuous. -/
def IsRegular (W : WeylSystem ω (H →L[ℂ] H)) : Prop :=
  ∀ (x : V) (ψ : H), Continuous fun t : ℝ => W (t • x) ψ

/-!

## B. Regularity from continuous matrix elements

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
  have hnorm (t : ℝ) : ‖W (t • x) ψ‖ = ‖ψ‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (W.mem_unitary hω _) ψ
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

end WeylSystem

end QuantumMechanics
