/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.FourMomentumOperator.SpectrumCondition
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitMeasure
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitMeasure
/-!

# The spectrum of the four-momentum operator

## i. Overview

The four-momentum operator along a four-vector `a` multiplies the wave function at each
four-momentum `k` of the orbit by `⟪k, a⟫ₘ`.
Along the time basis vector this operator measures energy divided by the speed of light.
For a massive particle with reference momentum `q`, the real approximate eigenvalues are
all numbers at or above `√⟪q, q⟫ₘ`, the mass times the speed of light.
For a massless particle the real approximate eigenvalues are all nonnegative numbers.
Zero is a limit of positive energies even though the massless orbit excludes zero momentum.

The argument uses approximate eigenvectors. Fix a complex number `z`. Suppose that every set of
four-momenta `k` of the orbit with `⟪k, a⟫ₘ` near `z` has positive measure. Fix a tolerance
`ε > 0`. The four-momenta `k` with `‖⟪k, a⟫ₘ - z‖ < ε` then form a set of positive measure. Take a
state whose wave function is a constant spin state on a part of finite positive measure of this
set, and zero elsewhere. Applying the four-momentum operator minus `z` to it multiplies its norm
by at most `ε`. So no constant `C` bounds the norm of every state `f` of the domain by `C` times
the norm of the operator minus `z` applied to `f`. In operator language, the operator minus `z`
is not bounded below. It has no bounded inverse, and `z` is in the spectrum. Such a `z` is an
approximate eigenvalue.

Suppose the measure is positive on every nonempty open set of the orbit. If `z` is a limit of
component values `⟪k, a⟫ₘ`, then each set `‖⟪k, a⟫ₘ - z‖ < ε` for `ε > 0` is open and nonempty.
This guarantees the positive measure needed above.
The Lorentz-invariant measures `Vector.massiveOrbitMeasure` and
`Vector.masslessOrbitMeasure` are positive on open sets.

On a massive orbit, every value of at least `√⟪q, q⟫ₘ` is the time component of a
four-momentum of the orbit. On a massless orbit, every positive value is. For every real number
`r` below these bounds, the operator minus `r` has a bounded inverse, by `SpectrumCondition.lean`.

## ii. Key results

- `exists_ne_zero_norm_fourMomentumOperator_sub_smul_le` : approximate eigenvectors.
- `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul` : suppose that for every
  `ε > 0` the four-momenta `k` with `‖⟪k, a⟫ₘ - z‖ < ε` have positive measure. Then
  no constant `C` gives `‖f‖ ≤ C * ‖fourMomentumOperator μ a f - z • f‖` for every state `f`.
  Here `a` is a four-vector and `μ` the measure on the orbit.
- `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure` : for a measure
  positive on open sets, every limit of values `⟪k, a⟫ₘ` on the orbit is an approximate
  eigenvalue.
- `exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_massiveOrbitMeasure_iff_lt_sqrt`:
  with the massive orbit measure, the real approximate eigenvalues of the energy divided by the
  speed of light are exactly the numbers from `√⟪q, q⟫ₘ` upwards.
- `exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_masslessOrbitMeasure_iff_neg`:
  with the massless orbit measure, they are exactly the nonnegative numbers.

## iii. Table of contents

- A. Approximate eigenvectors
- B. Measures positive on open sets
- C. The energy spectrum of a massive particle
- D. The energy spectrum of a massless particle

## iv. References

* Wikipedia, Spectrum (functional analysis), section Classification of points in the spectrum,
  subsection Approximate point spectrum. An operator minus `λ` that is not bounded below is not
  invertible, and `λ` is then an approximate eigenvalue.
  <https://en.wikipedia.org/wiki/Spectrum_(functional_analysis)#Approximate_point_spectrum>.
  [ref: wikipedia_spectrum_functional_analysis]
* Wikipedia, Multiplication operator, section Properties, the spectrum of a multiplication
  operator is the essential range of its function.
  <https://en.wikipedia.org/wiki/Multiplication_operator#Properties>.
  [ref: wikipedia_multiplication_operator]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open LorentzGroup MeasureTheory Filter
open scoped Lorentz.Vector

variable {q : Vector 3} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure (MulAction.orbit (restricted 3) q)}

/-!

## A. Approximate eigenvectors

-/

/-- Suppose that every set of four-momenta `k` of the orbit with `⟪k, a⟫ₘ` near `z` has positive
measure. Then for every `ε > 0` some nonzero state `f` has
`‖fourMomentumOperator μ a f - z • f‖ ≤ ε * ‖f‖`. Here `a` is a four-vector, `z` a complex number
and `μ` the measure on the orbit. -/
lemma exists_ne_zero_norm_fourMomentumOperator_sub_smul_le [SigmaFinite μ] [Nontrivial E]
    {a : SpaceTime 3} {z : ℂ}
    (h : ∀ ε > 0, 0 < μ {k | ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖ < ε}) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : (fourMomentumOperator (E := E) μ a).domain, (f : Lp E 2 μ) ≠ 0 ∧
      ‖fourMomentumOperator μ a f - z • (f : Lp E 2 μ)‖ ≤ ε * ‖(f : Lp E 2 μ)‖ := by
  have hS : MeasurableSet
      {k : MulAction.orbit (restricted 3) q | ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖ < ε} :=
    measurableSet_lt (by fun_prop) measurable_const
  obtain ⟨t, ht, hts, hpos, hfin⟩ := Measure.exists_subset_measure_lt_top hS (h ε hε)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hg := indicatorConstLp_coeFn (p := 2) (hs := ht) (hμs := hfin.ne) (c := v)
  have hdom : indicatorConstLp 2 ht hfin.ne v ∈ (fourMomentumOperator μ a).domain := by
    refine mem_domain_fourMomentumOperator_of_ae_eq_zero_of_lt_abs μ a (‖z‖ + ε) _ ?_
    filter_upwards [hg] with k hk hlt
    rw [hk, Set.indicator_of_notMem fun hkt => ?_]
    have hk' : ‖(⟪(k : Vector 3), a⟫ₘ : ℂ)‖ ≤ ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖ + ‖z‖ :=
      norm_le_norm_sub_add _ _
    have hkz : ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖ < ε := hts hkt
    rw [Complex.norm_real, Real.norm_eq_abs] at hk'
    linarith
  refine ⟨⟨_, hdom⟩, ?_, Lp.norm_le_mul_norm_of_ae_le_mul ?_⟩
  · rw [Ne, ← norm_eq_zero, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    exact (mul_pos (norm_pos_iff.2 hv) (Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hpos.ne' hfin.ne) _)).ne'
  filter_upwards [Lp.coeFn_sub (fourMomentumOperator μ a ⟨_, hdom⟩)
      (z • indicatorConstLp 2 ht hfin.ne v),
    coeFn_fourMomentumOperator μ a ⟨_, hdom⟩, Lp.coeFn_smul z (indicatorConstLp 2 ht hfin.ne v),
    hg] with k h1 h2 h3 h4
  rw [h1, Pi.sub_apply, h2, h3, Pi.smul_apply, ← sub_smul, norm_smul]
  by_cases hkt : k ∈ t
  · exact mul_le_mul_of_nonneg_right (hts hkt).le (norm_nonneg _)
  · rw [h4, Set.indicator_of_notMem hkt, norm_zero, mul_zero, mul_zero]

/-- Suppose that every set of four-momenta `k` of the orbit with `⟪k, a⟫ₘ` near the complex number
`z` has positive measure. Then no constant `C` gives
`‖f‖ ≤ C * ‖fourMomentumOperator μ a f - z • f‖` for every state `f` of the domain. Here `a` is a
four-vector and `μ` the measure on the orbit. -/
lemma not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul [SigmaFinite μ] [Nontrivial E]
    {a : SpaceTime 3} {z : ℂ}
    (h : ∀ ε > 0, 0 < μ {k | ‖(⟪(k : Vector 3), a⟫ₘ : ℂ) - z‖ < ε}) :
    ¬ ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ a).domain,
      ‖(f : Lp E 2 μ)‖ ≤ C * ‖fourMomentumOperator μ a f - z • (f : Lp E 2 μ)‖ := by
  rintro ⟨C, hC⟩
  obtain ⟨f, hf, hle⟩ := exists_ne_zero_norm_fourMomentumOperator_sub_smul_le (E := E) h
    (inv_pos.2 (by positivity : 0 < |C| + 1))
  have hpos : 0 < ‖(f : Lp E 2 μ)‖ := norm_pos_iff.2 hf
  have h1 : ‖(f : Lp E 2 μ)‖ ≤ |C| * ((|C| + 1)⁻¹ * ‖(f : Lp E 2 μ)‖) :=
    (hC f).trans ((mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hle (abs_nonneg C)))
  rw [← mul_assoc, ← div_eq_mul_inv, div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at h1
  nlinarith

/-!

## B. Measures positive on open sets

-/

/-- For an orbit measure positive on every nonempty open set, every limit of four-momentum
components along a four-vector `a` is an approximate eigenvalue of the four-momentum
operator along `a`. -/
lemma not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure [SigmaFinite μ]
    [μ.IsOpenPosMeasure] [Nontrivial E] {a : SpaceTime 3} {z : ℂ}
    (hz : z ∈ closure (Set.range fun k : MulAction.orbit (restricted 3) q =>
      (⟪(k : Vector 3), a⟫ₘ : ℂ))) :
    ¬ ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ a).domain,
      ‖(f : Lp E 2 μ)‖ ≤ C * ‖fourMomentumOperator μ a f - z • (f : Lp E 2 μ)‖ := by
  refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul fun ε hε => ?_
  obtain ⟨k₀, hk₀⟩ := Metric.mem_closure_range_iff.1 hz ε hε
  refine (isOpen_lt (by fun_prop) continuous_const).measure_pos μ ⟨k₀, ?_⟩
  rwa [Set.mem_ofPred_eq, ← dist_eq_norm, dist_comm]

/-!

## C. The energy spectrum of a massive particle

-/

section MassiveOrbit

variable (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

local notation "μₘ" => Vector.massiveOrbitMeasure hm ht

/-- For a massive particle, the real approximate eigenvalues of energy divided by the speed
of light are exactly the numbers at or above the mass times the speed of light. -/
lemma
    exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_massiveOrbitMeasure_iff_lt_sqrt
    [Nontrivial E] (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μₘ (Vector.basis (Sum.inl 0))).domain,
      ‖(f : Lp E 2 μₘ)‖ ≤
        C * ‖fourMomentumOperator μₘ (Vector.basis (Sum.inl 0)) f - (r : ℂ) • (f : Lp E 2 μₘ)‖) ↔
      r < √⟪q, q⟫ₘ := by
  refine ⟨fun h => not_le.1 fun hr => ?_, fun hr => ⟨(√⟪q, q⟫ₘ - r)⁻¹, fun f => ?_⟩⟩
  · obtain ⟨p, hp⟩ := Vector.exists_timeComponent_massiveOrbitEquiv_eq hm ht hr
    refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
      (subset_closure ⟨Vector.massiveOrbitEquiv hm ht p, ?_⟩) h
    beta_reduce
    rw [Vector.minkowskiProduct_symm, Vector.minkowskiProduct_basis_inl_left, hp]
  · have h := norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt μₘ
      (Vector.causallyFollows_zero_iff.2 ⟨hm.le, ht.le⟩) Vector.causallyFollows_zero_basis_inl
      (by rwa [Vector.minkowskiProduct_basis_inl_self, Real.sqrt_one, mul_one]) f
    rwa [Vector.minkowskiProduct_basis_inl_self, Real.sqrt_one, mul_one] at h

end MassiveOrbit

/-!

## D. The energy spectrum of a massless particle

-/

section MasslessOrbit

variable (hm : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

local notation "μ₀" => Vector.masslessOrbitMeasure hm ht

/-- For a massless particle, the real approximate eigenvalues of energy divided by the speed
of light are exactly the nonnegative numbers. -/
lemma
    exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_masslessOrbitMeasure_iff_neg
    [Nontrivial E] (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ₀ (Vector.basis (Sum.inl 0))).domain,
      ‖(f : Lp E 2 μ₀)‖ ≤
        C * ‖fourMomentumOperator μ₀ (Vector.basis (Sum.inl 0)) f - (r : ℂ) • (f : Lp E 2 μ₀)‖) ↔
      r < 0 := by
  refine ⟨fun h => not_le.1 fun hr => ?_, fun hr => ⟨(-r)⁻¹, fun f => ?_⟩⟩
  · refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
      (Metric.mem_closure_range_iff.2 fun ε hε => ?_) h
    obtain ⟨p, hp⟩ := Vector.exists_timeComponent_masslessOrbitEquiv_eq hm ht
      (by linarith : 0 < r + ε / 2)
    refine ⟨Vector.masslessOrbitEquiv hm ht p, ?_⟩
    rw [Vector.minkowskiProduct_symm, Vector.minkowskiProduct_basis_inl_left, hp, dist_eq_norm,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  · have h := norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt μ₀
      (Vector.causallyFollows_zero_iff.2 ⟨hm.ge, ht.le⟩) Vector.causallyFollows_zero_basis_inl
      (by rwa [hm, Vector.minkowskiProduct_basis_inl_self, Real.sqrt_zero, zero_mul]) f
    rwa [hm, Vector.minkowskiProduct_basis_inl_self, Real.sqrt_zero, zero_mul, zero_sub] at h

end MasslessOrbit

end Lorentz.ISL2C
