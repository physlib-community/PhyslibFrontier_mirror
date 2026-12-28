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
Along the unit vector of an axis of space it measures minus the momentum along that axis.

Take a future timelike four-vector `a`. For a massive particle with reference momentum `q`, the
real approximate eigenvalues of the operator along `a` are all numbers at or above
`√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. Along the time basis vector the bound is `√⟪q, q⟫ₘ`, the mass times the
speed of light. For a massless particle the real approximate eigenvalues are all nonnegative
numbers. Zero is a limit of positive values even though the massless orbit excludes zero
momentum.

Now take a future null four-vector `a`. An example is the time basis vector plus the unit vector
along an axis of space. Along it the operator measures energy divided by the speed of light
minus the momentum along that axis. For a massive or a massless particle, the real approximate
eigenvalues of the operator along a future null `a` are all nonnegative numbers. For a massive
particle zero is only a limit of positive values `⟪k, a⟫ₘ`.

Next take a spacelike four-vector `a`. For a massive or a massless particle, every real
number is an approximate eigenvalue of the operator along `a`. In particular this holds for each
component of the momentum.

The operator along the reversed four-vector `-a` is minus the operator along `a`. So reversing
`a` reverses the sign of the approximate eigenvalues. For a past timelike or past null `a` they are
the numbers at or below `-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)` for a massive particle. They are the nonpositive
numbers for a massless particle. Along the zero four-vector the operator is zero, and its only
approximate eigenvalue is zero. Every four-vector is future timelike or null, past timelike or
null, spacelike or zero. So these results give the real approximate eigenvalues along every
four-vector.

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

It remains to find the values `⟪k, a⟫ₘ` on the orbit. A Lorentz transformation of `a` does not
change them. A future timelike `a` is a Lorentz transformation of the time basis vector times
`√⟪a, a⟫ₘ`. On a massive orbit, every value of at least `√⟪q, q⟫ₘ` is the time component of a
four-momentum of the orbit. A future null `a` is a Lorentz transformation of the time basis
vector plus the unit vector along the x axis. Along it every positive value occurs on both
orbits. The same holds for a massless orbit and a future timelike `a`. A spacelike `a` is a
Lorentz transformation of the unit vector along the x axis times `√(-⟪a, a⟫ₘ)`. On both orbits,
every real number is the momentum along the x axis of a four-momentum of the orbit. For every
real number `r` below the bounds for a future timelike or future null `a`, the operator minus
`r` has a bounded inverse, by `SpectrumCondition.lean`. That file gives the same for every real
number above the bound for a past timelike or past null `a`.

## ii. Key results

- `exists_ne_zero_norm_fourMomentumOperator_sub_smul_le` : approximate eigenvectors.
- `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul` : suppose that for every
  `ε > 0` the four-momenta `k` with `‖⟪k, a⟫ₘ - z‖ < ε` have positive measure. Then
  no constant `C` gives `‖f‖ ≤ C * ‖fourMomentumOperator μ a f - z • f‖` for every state `f`.
  Here `a` is a four-vector and `μ` the measure on the orbit.
- `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure` : for a measure
  positive on open sets, every limit of values `⟪k, a⟫ₘ` on the orbit is an approximate
  eigenvalue.
- `exists_norm_le_mul_norm_fourMomentumOperator_neg_sub_smul_iff` : the approximate eigenvalues
  along `-a` are minus those along `a`.
- `exists_norm_le_mul_norm_fourMomentumOperator_zero_sub_smul_iff` : along the zero four-vector,
  the only approximate eigenvalue is zero, for a nonzero measure on the orbit.
- `exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_lt_sqrt` :
  with the massive orbit measure, the real approximate eigenvalues of the operator along a
  future timelike or future null four-vector `a` are exactly the numbers from
  `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ` upwards.
- `exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_massiveOrbitMeasure_iff_lt_sqrt`:
  with the massive orbit measure, the real approximate eigenvalues of the energy divided by the
  speed of light are exactly the numbers from `√⟪q, q⟫ₘ` upwards.
- `exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_neg_sqrt_lt` :
  with the massive orbit measure, the real approximate eigenvalues of the operator along a past
  timelike or past null four-vector `a` are exactly the numbers up to
  `-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)`.
- `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure` : with the
  massive orbit measure, every real number is an approximate eigenvalue of the operator along a
  spacelike four-vector.
- `exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure_iff_neg` : with
  the massless orbit measure, the real approximate eigenvalues of the operator along a future
  timelike or future null four-vector are exactly the nonnegative numbers.
- `exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_masslessOrbitMeasure_iff_neg`:
  with the massless orbit measure, the same holds for the energy divided by the speed of light.
- `exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure_iff_pos` : with
  the massless orbit measure, the real approximate eigenvalues of the operator along a past
  timelike or past null four-vector are exactly the nonpositive numbers.
- `not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure` : with the
  massless orbit measure, every real number is an approximate eigenvalue of the operator along a
  spacelike four-vector.

## iii. Table of contents

- A. Approximate eigenvectors
- B. Measures positive on open sets
- C. Reversed and zero four-vectors
- D. The spectrum of a massive particle
- E. The spectrum of a massless particle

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

## C. Reversed and zero four-vectors

-/

/-- Reversing the four-vector `a` reverses the sign of the approximate eigenvalues. Take a complex
number `z`. Some constant `C` bounds the norm of every state `f` of the domain by `C` times the norm
of the operator along `-a` minus `z` applied to `f`. This holds exactly when some constant does the
same for the operator along `a` minus `-z`. Here `μ` is the measure on the orbit. -/
lemma exists_norm_le_mul_norm_fourMomentumOperator_neg_sub_smul_iff {a : SpaceTime 3} (z : ℂ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ (-a)).domain,
      ‖(f : Lp E 2 μ)‖ ≤ C * ‖fourMomentumOperator μ (-a) f - z • (f : Lp E 2 μ)‖) ↔
    ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ a).domain,
      ‖(f : Lp E 2 μ)‖ ≤ C * ‖fourMomentumOperator μ a f - (-z) • (f : Lp E 2 μ)‖ := by
  have key : ∀ (f : Lp E 2 μ) (ha : f ∈ (fourMomentumOperator μ a).domain),
      ‖fourMomentumOperator μ (-a) ⟨f, (mem_domain_fourMomentumOperator_neg_iff μ).2 ha⟩ -
        z • f‖ = ‖fourMomentumOperator μ a ⟨f, ha⟩ - (-z) • f‖ := fun f ha => by
    rw [fourMomentumOperator_neg μ f ha, neg_smul, sub_neg_eq_add, ← norm_neg]
    congr 1
    abel
  refine ⟨fun ⟨C, hC⟩ => ⟨C, fun f => ?_⟩, fun ⟨C, hC⟩ => ⟨C, fun f => ?_⟩⟩
  · exact (hC ⟨f, (mem_domain_fourMomentumOperator_neg_iff μ).2 f.2⟩).trans_eq
      (congrArg (C * ·) (key f f.2))
  · have ha := (mem_domain_fourMomentumOperator_neg_iff μ).1 f.2
    exact (hC ⟨f, ha⟩).trans_eq (congrArg (C * ·) (key f ha).symm)

/-- The four-momentum operator along the zero four-vector has zero as its only approximate
eigenvalue. Some constant `C` bounds the norm of every state `f` by `C` times the norm of the
operator minus `z` applied to `f` exactly when the complex number `z` is nonzero. Here `μ` is a
nonzero measure on the orbit. -/
lemma exists_norm_le_mul_norm_fourMomentumOperator_zero_sub_smul_iff [SigmaFinite μ] [NeZero μ]
    [Nontrivial E] (z : ℂ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ 0).domain,
      ‖(f : Lp E 2 μ)‖ ≤ C * ‖fourMomentumOperator μ 0 f - z • (f : Lp E 2 μ)‖) ↔ z ≠ 0 := by
  refine ⟨fun h hz => not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul
    (fun ε hε => ?_) h, fun hz => ⟨‖z‖⁻¹, fun f => ?_⟩⟩
  · simp only [map_zero, Complex.ofReal_zero, hz, sub_zero, norm_zero, hε, Set.ofPred_true]
    exact Measure.measure_univ_pos.2 (NeZero.ne μ)
  · rw [fourMomentumOperator_zero, zero_sub, norm_neg, norm_smul,
      inv_mul_cancel_left₀ (norm_ne_zero_iff.2 hz)]

/-!

## D. The spectrum of a massive particle

-/

section MassiveOrbit

variable (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

local notation "μₘ" => Vector.massiveOrbitMeasure hm ht

/-- For a massive particle with reference momentum `q`, take a future timelike or future null
four-vector `a`. The real approximate eigenvalues of the four-momentum operator along `a` are
exactly the numbers at or above `√⟪q, q⟫ₘ * √⟪a, a⟫ₘ`. For a null `a` these are the nonnegative
numbers. -/
lemma exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_lt_sqrt
    [Nontrivial E] {a : SpaceTime 3} (ha : 0 ≤ ⟪a, a⟫ₘ) (hta : 0 < a.timeComponent) (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μₘ a).domain,
      ‖(f : Lp E 2 μₘ)‖ ≤ C * ‖fourMomentumOperator μₘ a f - (r : ℂ) • (f : Lp E 2 μₘ)‖) ↔
      r < √⟪q, q⟫ₘ * √⟪a, a⟫ₘ := by
  refine ⟨fun h => not_le.1 fun hr => ?_, fun hr => ⟨_,
    norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt μₘ
      (Vector.causallyFollows_zero_iff.2 ⟨hm.le, ht.le⟩)
      (Vector.causallyFollows_zero_iff.2 ⟨ha, hta.le⟩) hr⟩⟩
  rcases ha.lt_or_eq with ha | ha
  · have hs : 0 < √⟪a, a⟫ₘ := Real.sqrt_pos.2 ha
    obtain ⟨p, hp⟩ :=
      Vector.exists_timeComponent_massiveOrbitEquiv_eq hm ht ((le_div_iff₀ hs).2 hr)
    obtain ⟨k, hk⟩ := Vector.exists_minkowskiProduct_eq_of_mem_orbit
      (Vector.mem_orbit_sqrt_smul_basis_inl ha hta) (Vector.massiveOrbitEquiv hm ht p)
    refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
      (subset_closure ⟨k, ?_⟩) h
    beta_reduce
    rw [hk, map_smul, smul_eq_mul, Vector.minkowskiProduct_symm _ (Vector.basis _),
      Vector.minkowskiProduct_basis_inl_left, hp, mul_div_cancel₀ _ hs.ne']
  · rw [← ha, Real.sqrt_zero, mul_zero] at hr
    refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
      (Metric.mem_closure_range_iff.2 fun ε hε => ?_) h
    obtain ⟨k, hk⟩ := Vector.exists_minkowskiProduct_eq_of_pos hm.le ht ha.le hta
      (Or.inr ha.symm) (by linarith : 0 < r + ε / 2)
    refine ⟨k, ?_⟩
    rw [hk, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith

/-- For a massive particle, the real approximate eigenvalues of energy divided by the speed
of light are exactly the numbers at or above the mass times the speed of light. -/
lemma
    exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_massiveOrbitMeasure_iff_lt_sqrt
    [Nontrivial E] (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μₘ (Vector.basis (Sum.inl 0))).domain,
      ‖(f : Lp E 2 μₘ)‖ ≤
        C * ‖fourMomentumOperator μₘ (Vector.basis (Sum.inl 0)) f - (r : ℂ) • (f : Lp E 2 μₘ)‖) ↔
      r < √⟪q, q⟫ₘ := by
  have h := exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_lt_sqrt
    (E := E) hm ht (Vector.minkowskiProduct_basis_inl_self ▸ zero_le_one)
    (Vector.timeComponent_basis_sum_inl ▸ one_pos) r
  rwa [Vector.minkowskiProduct_basis_inl_self, Real.sqrt_one, mul_one] at h

/-- For a massive particle with reference momentum `q`, take a past timelike or past null
four-vector `a`. The real approximate eigenvalues of the four-momentum operator along `a` are
exactly the numbers at or below `-(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ)`. -/
lemma exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_neg_sqrt_lt
    [Nontrivial E] {a : SpaceTime 3} (ha : 0 ≤ ⟪a, a⟫ₘ) (hta : a.timeComponent < 0) (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μₘ a).domain,
      ‖(f : Lp E 2 μₘ)‖ ≤ C * ‖fourMomentumOperator μₘ a f - (r : ℂ) • (f : Lp E 2 μₘ)‖) ↔
      -(√⟪q, q⟫ₘ * √⟪a, a⟫ₘ) < r := by
  obtain ⟨b, rfl⟩ : ∃ b : SpaceTime 3, a = -b := ⟨-a, (neg_neg a).symm⟩
  rw [Vector.minkowskiProduct_neg_neg] at ha ⊢
  rw [Vector.timeComponent_neg, neg_lt_zero] at hta
  rw [exists_norm_le_mul_norm_fourMomentumOperator_neg_sub_smul_iff, ← Complex.ofReal_neg,
    exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure_iff_lt_sqrt hm ht ha
      hta, neg_lt]

/-- For a massive particle, take a spacelike four-vector `a`. Every real number `r` is an
approximate eigenvalue of the four-momentum operator along `a`. So no constant `C` bounds the norm
of every state `f` of the domain by `C` times the norm of the operator minus `r` applied to `f`. -/
lemma not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure
    [Nontrivial E] {a : SpaceTime 3} (ha : ⟪a, a⟫ₘ < 0) (r : ℝ) :
    ¬ ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μₘ a).domain,
      ‖(f : Lp E 2 μₘ)‖ ≤ C * ‖fourMomentumOperator μₘ a f - (r : ℂ) • (f : Lp E 2 μₘ)‖ := by
  have hs : 0 < √(-⟪a, a⟫ₘ) := Real.sqrt_pos.2 (neg_pos.2 ha)
  obtain ⟨k, hk⟩ := Vector.exists_minkowskiProduct_eq_of_mem_orbit
    (Vector.mem_orbit_sqrt_neg_smul_basis_inr ha 0)
    (Vector.massiveOrbitEquiv hm ht (-(r / √(-⟪a, a⟫ₘ)) • EuclideanSpace.single 0 1))
  refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
    (subset_closure ⟨k, ?_⟩)
  beta_reduce
  rw [hk, map_smul, smul_eq_mul, Vector.minkowskiProduct_symm _ (Vector.basis _),
    Vector.minkowskiProduct_basis_inr_left,
    Vector.spatialPart_massiveOrbitEquiv]
  simp [mul_div_cancel₀ _ hs.ne']

/-- For a massive particle, every real number is an approximate eigenvalue of the component of
the momentum along any axis `i` of space. -/
lemma not_exists_norm_le_mul_norm_fourMomentumOperator_basis_inr_sub_smul_massiveOrbitMeasure
    [Nontrivial E] (i : Fin 3) (r : ℝ) :
    ¬ ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μₘ (Vector.basis (Sum.inr i))).domain,
      ‖(f : Lp E 2 μₘ)‖ ≤
        C * ‖fourMomentumOperator μₘ (Vector.basis (Sum.inr i)) f - (r : ℂ) • (f : Lp E 2 μₘ)‖ :=
  not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_massiveOrbitMeasure hm ht
    ((Vector.minkowskiProduct_basis_inr_self i).trans_lt neg_one_lt_zero) r

end MassiveOrbit

/-!

## E. The spectrum of a massless particle

-/

section MasslessOrbit

variable (hm : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

local notation "μ₀" => Vector.masslessOrbitMeasure hm ht

/-- For a massless particle, take a future timelike or future null four-vector `a`. The real
approximate eigenvalues of the four-momentum operator along `a` are exactly the nonnegative
numbers. -/
lemma exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure_iff_neg
    [Nontrivial E] {a : SpaceTime 3} (ha : 0 ≤ ⟪a, a⟫ₘ) (hta : 0 < a.timeComponent) (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ₀ a).domain,
      ‖(f : Lp E 2 μ₀)‖ ≤ C * ‖fourMomentumOperator μ₀ a f - (r : ℂ) • (f : Lp E 2 μ₀)‖) ↔
      r < 0 := by
  refine ⟨fun h => not_le.1 fun hr => ?_, fun hr => ⟨(-r)⁻¹, fun f => ?_⟩⟩
  · refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
      (Metric.mem_closure_range_iff.2 fun ε hε => ?_) h
    obtain ⟨k, hk⟩ := Vector.exists_minkowskiProduct_eq_of_pos hm.ge ht ha hta (Or.inl hm)
      (by linarith : 0 < r + ε / 2)
    refine ⟨k, ?_⟩
    rw [hk, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_neg (by linarith)]
    linarith
  · have h := norm_le_mul_norm_fourMomentumOperator_sub_smul_of_lt μ₀
      (Vector.causallyFollows_zero_iff.2 ⟨hm.ge, ht.le⟩)
      (Vector.causallyFollows_zero_iff.2 ⟨ha, hta.le⟩) (by rwa [hm, Real.sqrt_zero, zero_mul]) f
    rwa [hm, Real.sqrt_zero, zero_mul, zero_sub] at h

/-- For a massless particle, the real approximate eigenvalues of energy divided by the speed
of light are exactly the nonnegative numbers. -/
lemma
    exists_norm_le_mul_norm_fourMomentumOperator_basis_inl_sub_smul_masslessOrbitMeasure_iff_neg
    [Nontrivial E] (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ₀ (Vector.basis (Sum.inl 0))).domain,
      ‖(f : Lp E 2 μ₀)‖ ≤
        C * ‖fourMomentumOperator μ₀ (Vector.basis (Sum.inl 0)) f - (r : ℂ) • (f : Lp E 2 μ₀)‖) ↔
      r < 0 :=
  exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure_iff_neg hm ht
    (Vector.minkowskiProduct_basis_inl_self ▸ zero_le_one)
    (Vector.timeComponent_basis_sum_inl ▸ one_pos) r

/-- For a massless particle, take a past timelike or past null four-vector `a`. The real
approximate eigenvalues of the four-momentum operator along `a` are exactly the nonpositive
numbers. -/
lemma exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure_iff_pos
    [Nontrivial E] {a : SpaceTime 3} (ha : 0 ≤ ⟪a, a⟫ₘ) (hta : a.timeComponent < 0) (r : ℝ) :
    (∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ₀ a).domain,
      ‖(f : Lp E 2 μ₀)‖ ≤ C * ‖fourMomentumOperator μ₀ a f - (r : ℂ) • (f : Lp E 2 μ₀)‖) ↔
      0 < r := by
  obtain ⟨b, rfl⟩ : ∃ b : SpaceTime 3, a = -b := ⟨-a, (neg_neg a).symm⟩
  rw [Vector.minkowskiProduct_neg_neg] at ha
  rw [Vector.timeComponent_neg, neg_lt_zero] at hta
  rw [exists_norm_le_mul_norm_fourMomentumOperator_neg_sub_smul_iff, ← Complex.ofReal_neg,
    exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure_iff_neg hm ht ha
      hta, neg_lt_zero]

/-- For a massless particle, take a spacelike four-vector `a`. Every real number `r` is an
approximate eigenvalue of the four-momentum operator along `a`. So no constant `C` bounds the norm
of every state `f` of the domain by `C` times the norm of the operator minus `r` applied to `f`. -/
lemma not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure
    [Nontrivial E] {a : SpaceTime 3} (ha : ⟪a, a⟫ₘ < 0) (r : ℝ) :
    ¬ ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ₀ a).domain,
      ‖(f : Lp E 2 μ₀)‖ ≤ C * ‖fourMomentumOperator μ₀ a f - (r : ℂ) • (f : Lp E 2 μ₀)‖ := by
  have hs : 0 < √(-⟪a, a⟫ₘ) := Real.sqrt_pos.2 (neg_pos.2 ha)
  have hp : -(r / √(-⟪a, a⟫ₘ)) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      EuclideanSpace.single 1 1 ≠ 0 := fun h => by
    simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  obtain ⟨k, hk⟩ := Vector.exists_minkowskiProduct_eq_of_mem_orbit
    (Vector.mem_orbit_sqrt_neg_smul_basis_inr ha 0) (Vector.masslessOrbitEquiv hm ht ⟨_, hp⟩)
  refine not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_of_mem_closure
    (subset_closure ⟨k, ?_⟩)
  beta_reduce
  rw [hk, map_smul, smul_eq_mul, Vector.minkowskiProduct_symm _ (Vector.basis _),
    Vector.minkowskiProduct_basis_inr_left,
    Vector.spatialPart_masslessOrbitEquiv]
  simp [mul_div_cancel₀ _ hs.ne']

/-- For a massless particle, every real number is an approximate eigenvalue of the component of
the momentum along any axis `i` of space. -/
lemma not_exists_norm_le_mul_norm_fourMomentumOperator_basis_inr_sub_smul_masslessOrbitMeasure
    [Nontrivial E] (i : Fin 3) (r : ℝ) :
    ¬ ∃ C : ℝ, ∀ f : (fourMomentumOperator (E := E) μ₀ (Vector.basis (Sum.inr i))).domain,
      ‖(f : Lp E 2 μ₀)‖ ≤
        C * ‖fourMomentumOperator μ₀ (Vector.basis (Sum.inr i)) f - (r : ℂ) • (f : Lp E 2 μ₀)‖ :=
  not_exists_norm_le_mul_norm_fourMomentumOperator_sub_smul_masslessOrbitMeasure hm ht
    ((Vector.minkowskiProduct_basis_inr_self i).trans_lt neg_one_lt_zero) r

end MasslessOrbit

end Lorentz.ISL2C
