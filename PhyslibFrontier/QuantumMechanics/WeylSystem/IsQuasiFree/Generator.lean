/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.Generator
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Basic
/-!

# Field operators in a quasi-free state

## i. Overview

Let `W` be a Weyl system on a Hilbert space, for the symplectic form `ω` on phase space. The field
operator `Φ(x)` of a phase-space vector `x` is the generator of the Weyl operators `W(t x)`, where
`t` is a real parameter. It is `WeylSystem.generator`, defined by
`Φ(x) ψ = lim_{t → 0} (W(t x) ψ - ψ) / (i t)`
on the states `ψ` for which this limit exists.

Let `Ψ` be a quasi-free state with covariance `η`. Then `⟨Ψ, W(t x) Ψ⟩ = e^{-t² η(x, x)/4}` is the
characteristic function of a Gaussian distribution of `Φ(x)`, with mean `0` and variance
`η(x, x)/2`.

In this module we show that `Φ(x) Ψ` exists, without assuming that the Weyl system is regular.
Every product `Φ(x₁) ⋯ Φ(xₙ)` of field operators is also defined on `Ψ`.

We then find the mean, the variance and the two-point function
`⟨Φ(x) Ψ, Φ(y) Ψ⟩ = (η(x, y) + η(y, x))/4 + iω(x, y)/2`
of the fields of two phase-space vectors `x` and `y`. Its real part is the symmetrised covariance of
the two fields. Its imaginary part comes from the commutator `[Φ(x), Φ(y)] = iω(x, y)`.

The two-point function also gives the derivative of the Weyl correlation `⟨Ψ, W(y) W(t x) Ψ⟩` at
`t = 0`, which is `-⟨Φ(y) Ψ, Φ(x) Ψ⟩ ⟨Ψ, W(y) Ψ⟩`. This derivative is used to prove Wick's rule.

## ii. Key results

- `WeylSystem.IsQuasiFree.mem_domain_generator` : a quasi-free state is in the domain of every
  field operator.
- `WeylSystem.IsQuasiFree.mem_domain_prod_generator` : products of field operators are defined on a
  quasi-free state.
- `WeylSystem.IsQuasiFree.mem_domain_prod_generator_apply` : products of field operators are also
  defined on a displaced quasi-free state.
- `WeylSystem.IsQuasiFree.inner_generator_eq_zero` : the fields have mean zero.
- `WeylSystem.IsQuasiFree.inner_generator_generator` : the two-point function of the fields.
- `WeylSystem.IsQuasiFree.inner_generator_add_smul_generator` : the two-point function is
  real-linear in its first phase-space vector.
- `WeylSystem.IsQuasiFree.norm_generator_sq` : the variance of a field.
- `WeylSystem.IsQuasiFree.hasDerivAt_inner_apply_apply_smul` : the derivative of a Weyl correlation.
- `WeylSystem.IsQuasiFree.inner_apply_of_mem_graph_generator` : the correlation of a Weyl operator
  with a state to which one more field is applied.
- `WeylSystem.IsQuasiFree.inner_apply_generator_apply` : the mean of a field in a displaced
  quasi-free state.
- `WeylSystem.IsQuasiFree.norm_generator_apply_sub_sq` : the variance of a field in a displaced
  quasi-free state.

## iii. Table of contents

- A. Difference quotients of the Weyl operators
- B. Domains of the field operators
- C. Mean, two-point function and variance
- D. The derivative of a Weyl correlation
- E. Fields in a displaced quasi-free state

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operators of a regular representation, defined with Stone's
  theorem), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1, Theorem 9.3, part (1) (the two-point function of the fields),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem3. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex Filter Topology
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem ω (H →L[ℂ] H)} {η : LinearMap.BilinForm ℝ V} {Ψ : H}

/-!

## A. Difference quotients of the Weyl operators

-/

/-- In a quasi-free state `Ψ`, the expectation value `⟨Ψ, W(t x) Ψ⟩` of the Weyl operator `W(t x)`
has slope zero at `t = 0`, for every phase-space vector `x`. -/
lemma IsQuasiFree.tendsto_inv_smul_inner_apply_smul_sub_one (h : W.IsQuasiFree η Ψ) (x : V) :
    Tendsto (fun t : ℝ => t⁻¹ • (⟪Ψ, W (t • x) Ψ⟫_ℂ - 1)) (𝓝[≠] 0) (𝓝 0) := by
  have hg : HasDerivAt (fun t : ℝ => ⟪Ψ, W (t • x) Ψ⟫_ℂ) 0 0 := by
    have := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.pow 2).mul_const (-(η x x : ℂ) / 4)).cexp
    convert this using 1
    · ext t
      rw [h]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, Pi.pow_apply, id_eq]
      push_cast
      ring_nf
    · simp
  simpa [h.norm_eq_one] using hasDerivAt_iff_tendsto_slope_zero.1 hg

/-- The overlap of the difference quotients `(W(s x) Ψ - Ψ) / (i s)` and `(W(t y) Ψ - Ψ) / (i t)`
of a quasi-free state `Ψ`, for phase-space vectors `x` and `y` and real numbers `s` and `t`, written
with the expectation values `⟨Ψ, W(s x) Ψ⟩` and `⟨Ψ, W(t y) Ψ⟩` of the Weyl operators. -/
lemma IsQuasiFree.inner_smul_apply_smul_sub_smul_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x y : V)
    (s t : ℝ) :
    ⟪((s : ℂ) * I)⁻¹ • (W (s • x) Ψ - Ψ), ((t : ℂ) * I)⁻¹ • (W (t • y) Ψ - Ψ)⟫_ℂ =
      (s⁻¹ • (⟪Ψ, W (s • x) Ψ⟫_ℂ - 1)) * (t⁻¹ • (⟪Ψ, W (t • y) Ψ⟫_ℂ - 1)) +
        ⟪Ψ, W (s • x) Ψ⟫_ℂ * ⟪Ψ, W (t • y) Ψ⟫_ℂ * ((s * t)⁻¹ •
          (cexp ((s * t : ℝ) * ((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) - 1)) := by
  have hst : ⟪W (s • x) Ψ, W (t • y) Ψ⟫_ℂ = ⟪Ψ, W (s • x) Ψ⟫_ℂ * ⟪Ψ, W (t • y) Ψ⟫_ℂ *
      cexp ((s * t : ℝ) * ((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) := by
    rw [h.inner_apply_apply, h, h, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring
  have hs : ⟪W (s • x) Ψ, Ψ⟫_ℂ = ⟪Ψ, W (s • x) Ψ⟫_ℂ := by
    rw [inner_apply_eq_inner_apply_neg, h, h]
    simp only [map_neg, LinearMap.neg_apply, neg_neg]
  rw [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right, inner_sub_right, hst, hs,
    inner_self_eq_norm_sq_to_K, h.norm_eq_one]
  generalize ⟪Ψ, W (s • x) Ψ⟫_ℂ = A, ⟪Ψ, W (t • y) Ψ⟫_ℂ = B
  simp only [Complex.real_smul, ofReal_inv, ofReal_mul, RCLike.ofReal_one, one_pow, mul_inv, inv_I,
    mul_neg, map_neg, map_mul, map_inv₀, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

/-- For phase-space vectors `x` and `y`, the overlap of the difference quotients
`(W(s x) Ψ - Ψ) / (i s)` and `(W(t y) Ψ - Ψ) / (i t)` of a quasi-free state `Ψ` with covariance `η`
tends to `(η(x, y) + η(y, x))/4 + iω(x, y)/2` as the real numbers `s` and `t` tend to `0`. Here
`W(s x)` and `W(t y)` are Weyl operators and `ω` is the symplectic form. -/
lemma IsQuasiFree.tendsto_inner_smul_apply_smul_sub_smul_apply_smul_sub (h : W.IsQuasiFree η Ψ)
    (x y : V) :
    Tendsto (fun p : ℝ × ℝ => ⟪((p.1 : ℂ) * I)⁻¹ • (W (p.1 • x) Ψ - Ψ),
      ((p.2 : ℂ) * I)⁻¹ • (W (p.2 • y) Ψ - Ψ)⟫_ℂ) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0)
      (𝓝 ((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) := by
  have hone (z : V) : Tendsto (fun t : ℝ => ⟪Ψ, W (t • z) Ψ⟫_ℂ) (𝓝[≠] 0) (𝓝 1) := by
    have := ((tendsto_id.mono_left nhdsWithin_le_nhds).smul
      (h.tendsto_inv_smul_inner_apply_smul_sub_one z)).add_const 1
    rw [zero_smul, zero_add] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    rw [id, smul_smul, mul_inv_cancel₀ ht, one_smul, sub_add_cancel]
  have hmul : Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_mul.tendsto ((0 : ℝ), (0 : ℝ))).mono_left
        (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds |>.trans (nhds_prod_eq).ge)
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact mul_ne_zero hp.1 hp.2
  set G : ℂ := (η x y + η y x : ℂ) / 4 + I * ω x y / 2
  have hd : HasDerivAt (fun u : ℝ => exp (u * G)) G 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const G).cexp
  have hexp := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hmul
  simp only [zero_add, ofReal_zero, zero_mul, Complex.exp_zero] at hexp
  have hlim := (((h.tendsto_inv_smul_inner_apply_smul_sub_one x).comp tendsto_fst).mul
    ((h.tendsto_inv_smul_inner_apply_smul_sub_one y).comp tendsto_snd)).add
    ((((hone x).comp tendsto_fst).mul ((hone y).comp tendsto_snd)).mul hexp)
  rw [mul_zero, zero_add, one_mul, one_mul] at hlim
  exact hlim.congr fun p => (h.inner_smul_apply_smul_sub_smul_apply_smul_sub x y p.1 p.2).symm

/-!

## B. Domains of the field operators

-/

/-- A quasi-free state lies in the domain of every field operator. -/
lemma IsQuasiFree.mem_domain_generator (h : W.IsQuasiFree η Ψ) (x : V) :
    Ψ ∈ (W.generator x).domain :=
  W.mem_domain_generator_of_tendsto_inner x
    (h.tendsto_inner_smul_apply_smul_sub_smul_apply_smul_sub x x)

/-- In a quasi-free state `Ψ`, the expectation value `⟨Ψ, W(y) Ψ⟩` is a smooth function of the
coefficients `r` of the combination `y = ∑ᵢ rᵢ zᵢ` of phase-space vectors `zᵢ`. -/
private lemma IsQuasiFree.contDiff_inner_apply_sum_smul (h : W.IsQuasiFree η Ψ) {m : ℕ}
    (z : Fin m → V) :
    ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => ⟪Ψ, W (∑ i, r i • z i) Ψ⟫_ℂ := by
  have hη : ContDiff ℝ (⊤ : ℕ∞) fun r : Fin m → ℝ => η (∑ i, r i • z i) (∑ i, r i • z i) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  convert ((ofRealCLM.contDiff.comp hη).neg.div_const 4).cexp using 1
  exact funext fun r => h _

/-- Every product `Φ(x₁) ⋯ Φ(xₙ)` of field operators is defined on a quasi-free state `Ψ`, for
phase-space vectors `x₁, …, xₙ`. -/
lemma IsQuasiFree.mem_domain_prod_generator (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V) :
    Ψ ∈ (List.ofFn fun i => W.generator (x i)).prod.domain :=
  W.mem_domain_prod_generator_of_contDiff_inner h.contDiff_inner_apply_sum_smul x

/-- The displaced state `W(y) Ψ` of a quasi-free state `Ψ` lies in the domain of the field operator
of every phase-space vector `x`, for a phase-space vector `y` and an antisymmetric symplectic
form. -/
lemma IsQuasiFree.mem_domain_generator_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    W y Ψ ∈ (W.generator x).domain :=
  (W.generator x).mem_domain_of_mem_graph
    (W.apply_mem_graph_generator x hω y ((W.generator x).mem_graph ⟨Ψ, h.mem_domain_generator x⟩))

/-- Every product `Φ(x₁) ⋯ Φ(xₙ)` of field operators is defined on the displaced state `W(y) Ψ` of
a quasi-free state `Ψ`. Here `x₁, …, xₙ` and `y` are phase-space vectors, and the symplectic form is
antisymmetric. -/
lemma IsQuasiFree.mem_domain_prod_generator_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (y : V)
    {n : ℕ} (x : Fin n → V) : W y Ψ ∈ (List.ofFn fun i => W.generator (x i)).prod.domain := by
  refine W.mem_domain_prod_generator_of_contDiff_inner (fun z => ?_) x
  have hy : ContDiff ℝ (⊤ : ℕ∞) fun r : Fin _ → ℝ => ω y (∑ i, r i • z i) := by
    simp only [map_sum, map_smul, smul_eq_mul]
    fun_prop
  convert ((contDiff_const (c := I)).mul (ofRealCLM.contDiff.comp hy)).cexp.mul
    (h.contDiff_inner_apply_sum_smul z) using 1
  refine funext fun r => ?_
  rw [W.inner_apply_apply_apply hω]
  rfl

/-- For a quasi-free state `Ψ` and a phase-space vector `x`, the difference quotients
`(W(t x) Ψ - Ψ) / (i t)` of the Weyl operators `W(t x)` tend to `Φ(x) Ψ` as `t → 0`, with the field
operator `Φ(x)`. -/
lemma IsQuasiFree.tendsto_smul_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x : V) :
    Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹ • (W (t • x) Ψ - Ψ)) (𝓝[≠] 0)
      (𝓝 (W.generator x ⟨Ψ, h.mem_domain_generator x⟩)) :=
  (W.mem_graph_generator_iff x _ _).1 ((W.generator x).mem_graph ⟨Ψ, h.mem_domain_generator x⟩)

/-!

## C. Mean, two-point function and variance

-/

/-- Every field has mean zero in a quasi-free state. -/
lemma IsQuasiFree.inner_generator_eq_zero (h : W.IsQuasiFree η Ψ) (x : V) :
    ⟪Ψ, W.generator x ⟨Ψ, h.mem_domain_generator x⟩⟫_ℂ = 0 := by
  have hlim := (h.tendsto_inv_smul_inner_apply_smul_sub_one x).const_mul I⁻¹
  rw [mul_zero] at hlim
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := Ψ)).inner (𝕜 := ℂ)
    (h.tendsto_smul_apply_smul_sub x)) (hlim.congr fun t => ?_)
  rw [inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one,
    Complex.real_smul, ofReal_inv, mul_inv, RCLike.ofReal_one, one_pow]
  ring

/-- The two-point function `⟨Φ(x) Ψ, Φ(y) Ψ⟩` of the field operators `Φ(x)` and `Φ(y)` in a
quasi-free state `Ψ` with covariance `η` is `(η(x, y) + η(y, x))/4 + iω(x, y)/2`. Here `x` and `y`
are phase-space vectors and `ω` is the symplectic form. -/
lemma IsQuasiFree.inner_generator_generator (h : W.IsQuasiFree η Ψ) (x y : V) :
    ⟪W.generator x ⟨Ψ, h.mem_domain_generator x⟩,
      W.generator y ⟨Ψ, h.mem_domain_generator y⟩⟫_ℂ =
      (η x y + η y x : ℂ) / 4 + I * ω x y / 2 :=
  tendsto_nhds_unique (((h.tendsto_smul_apply_smul_sub x).comp tendsto_fst).inner
    ((h.tendsto_smul_apply_smul_sub y).comp tendsto_snd))
    (h.tendsto_inner_smul_apply_smul_sub_smul_apply_smul_sub x y)

/-- The two-point function `⟨Φ(y) Ψ, Φ(z) Ψ⟩` of a quasi-free state `Ψ` is real-linear in the
phase-space vector `y`. For a displacement of `y` by `t x`, with `t` real, it changes by
`t ⟨Φ(x) Ψ, Φ(z) Ψ⟩`. -/
lemma IsQuasiFree.inner_generator_add_smul_generator (h : W.IsQuasiFree η Ψ) (x y z : V) (t : ℝ) :
    ⟪W.generator (y + t • x) ⟨Ψ, h.mem_domain_generator _⟩,
      W.generator z ⟨Ψ, h.mem_domain_generator z⟩⟫_ℂ =
      ⟪W.generator y ⟨Ψ, h.mem_domain_generator y⟩,
        W.generator z ⟨Ψ, h.mem_domain_generator z⟩⟫_ℂ +
      t * ⟪W.generator x ⟨Ψ, h.mem_domain_generator x⟩,
        W.generator z ⟨Ψ, h.mem_domain_generator z⟩⟫_ℂ := by
  simp only [h.inner_generator_generator, map_add, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- For an antisymmetric symplectic form `ω`, the variance of the field of a phase-space vector `x`
in a quasi-free state with covariance `η` is `η(x, x)/2`. -/
lemma IsQuasiFree.norm_generator_sq (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x : V) :
    ‖W.generator x ⟨Ψ, h.mem_domain_generator x⟩‖ ^ 2 = η x x / 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.inner_generator_generator, hω.self_eq_zero x]
  simp only [ofReal_zero, mul_zero, zero_div, add_zero, RCLike.re_to_complex, div_ofNat_re, add_re,
    ofReal_re]
  ring

/-!

## D. The derivative of a Weyl correlation

-/

/-- In a quasi-free state `Ψ`, the correlation `⟨Ψ, W(y) W(t x) Ψ⟩` of the Weyl operators `W(y)`
and `W(t x)` has the derivative `-⟨Φ(y) Ψ, Φ(x) Ψ⟩ ⟨Ψ, W(y) Ψ⟩` at `t = 0`. Here `x` and `y` are
phase-space vectors, with the field operators `Φ(x)` and `Φ(y)`. -/
lemma IsQuasiFree.hasDerivAt_inner_apply_apply_smul (h : W.IsQuasiFree η Ψ) (x y : V) :
    HasDerivAt (fun t : ℝ => ⟪Ψ, W y (W (t • x) Ψ)⟫_ℂ)
      (-⟪W.generator y ⟨Ψ, h.mem_domain_generator y⟩,
        W.generator x ⟨Ψ, h.mem_domain_generator x⟩⟫_ℂ * ⟪Ψ, W y Ψ⟫_ℂ) 0 := by
  rw [h.inner_generator_generator]
  set G : ℂ := (η y x + η x y : ℂ) / 4 + I * ω y x / 2 with hG
  have hone : HasDerivAt (fun t : ℝ => ⟪Ψ, W (t • x) Ψ⟫_ℂ) 0 0 :=
    hasDerivAt_iff_tendsto_slope_zero.2 (by
      simpa [h.norm_eq_one] using h.tendsto_inv_smul_inner_apply_smul_sub_one x)
  have hpair : HasDerivAt (fun t : ℝ => cexp (-(t * G))) (-G) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const G).neg.cexp
  refine (((hone.mul hpair).const_mul ⟪Ψ, W y Ψ⟫_ℂ).congr_of_eventuallyEq
    (.of_forall fun t => ?_)).congr_deriv ?_
  · simp only [← mul_apply_eq_comp, h.inner_apply_mul_apply, Pi.mul_apply, hG, map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    push_cast
    ring_nf
  · simp [h.norm_eq_one, mul_comm]

/-- A field `Φ(x)` is added to a correlation in a quasi-free state `Ψ`. Suppose that a state `φ`
in the domain of `Φ(x)` has the correlations `⟨Ψ, W(z) φ⟩ = ⟨Ψ, W(z) Ψ⟩ F(z)` with the Weyl
operators `W(z)`. Then `⟨Ψ, W(y) Φ(x) φ⟩` is `⟨Ψ, W(y) Ψ⟩` times
`i ⟨Φ(y) Ψ, Φ(x) Ψ⟩ F(y) - i F'`, with `F'` the derivative of `F` at `y` in the direction `x`. -/
lemma IsQuasiFree.inner_apply_of_mem_graph_generator (h : W.IsQuasiFree η Ψ) {x : V} {φ χ : H}
    (hφ : (φ, χ) ∈ (W.generator x).graph) {F : V → ℂ} (hF : ∀ z, ⟪Ψ, W z φ⟫_ℂ = ⟪Ψ, W z Ψ⟫_ℂ * F z)
    {y : V} {F' : ℂ} (hF' : HasLineDerivAt ℝ F F' y x) :
    ⟪Ψ, W y χ⟫_ℂ = ⟪Ψ, W y Ψ⟫_ℂ * (I * ⟪W.generator y ⟨Ψ, h.mem_domain_generator y⟩,
      W.generator x ⟨Ψ, h.mem_domain_generator x⟩⟫_ℂ * F y - I * F') := by
  have hmove (t : ℝ) (ψ : H) : ⟪Ψ, W y (W (t • x) ψ)⟫_ℂ =
      cexp (-(I * ω y (t • x)) / 2) * ⟪Ψ, W (y + t • x) ψ⟫_ℂ := by
    rw [← mul_apply_eq_comp, apply_mul_apply, smul_apply, inner_smul_right]
  have hd := (W.hasDerivAt_inner_apply_apply_smul x Ψ y hφ).unique
    (((h.hasDerivAt_inner_apply_apply_smul x y).mul hF').congr_of_eventuallyEq
      (.of_forall fun t => (hmove t φ).trans (by rw [Pi.mul_apply, hmove, hF, mul_assoc])))
  simp only [zero_smul, add_zero, apply_zero, one_apply_eq_self] at hd
  linear_combination -I * hd + ⟪Ψ, W y χ⟫_ℂ * I_sq

/-!

## E. Fields in a displaced quasi-free state

The Weyl operator `W(y)` of a phase-space vector `y` displaces a quasi-free state `Ψ` to the state
`W(y) Ψ`. There the field `Φ(x)` of a phase-space vector `x` has the mean `ω(y, x)`, and the same
variance as in `Ψ`.

-/

/-- On a displaced quasi-free state, `Φ(x) W(y) Ψ = W(y) Φ(x) Ψ + ω(y, x) W(y) Ψ`, for phase-space
vectors `x` and `y`. So displacing by `W(y)` adds the number `ω(y, x)` to the field operator `Φ(x)`,
with the symplectic form `ω`. -/
lemma IsQuasiFree.generator_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    W.generator x ⟨W y Ψ, h.mem_domain_generator_apply hω x y⟩ =
      W y (W.generator x ⟨Ψ, h.mem_domain_generator x⟩) + (ω y x : ℂ) • W y Ψ := by
  have hg := W.apply_mem_graph_generator x hω y
    ((W.generator x).mem_graph ⟨Ψ, h.mem_domain_generator x⟩)
  rw [← (LinearPMap.image_iff (h.mem_domain_generator_apply hω x y)).2 hg]
  simp [← LinearMap.IsAlt.neg hω y x]

/-- The mean of the field `Φ(x)` in the displaced quasi-free state `W(y) Ψ` is `ω(y, x)`. Here `x`
and `y` are phase-space vectors and `ω` is the symplectic form. -/
lemma IsQuasiFree.inner_apply_generator_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    ⟪W y Ψ, W.generator x ⟨W y Ψ, h.mem_domain_generator_apply hω x y⟩⟫_ℂ = ω y x := by
  have hW (φ : H) : ⟪W y Ψ, W y φ⟫_ℂ = ⟪Ψ, φ⟫_ℂ := by
    rw [inner_apply_eq_inner_apply_neg, W.apply_neg_apply hω]
  rw [h.generator_apply hω, inner_add_right, inner_smul_right, hW, hW, h.inner_generator_eq_zero,
    inner_self_eq_norm_sq_to_K, h.norm_eq_one]
  simp

/-- The variance of the field `Φ(x)` about `ω(y, x)` in the displaced quasi-free state `W(y) Ψ` is
`η(x, x)/2`, as in the state `Ψ` with covariance `η`. Here `x` and `y` are phase-space vectors and
`ω` is the symplectic form. -/
lemma IsQuasiFree.norm_generator_apply_sub_sq (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    ‖W.generator x ⟨W y Ψ, h.mem_domain_generator_apply hω x y⟩ - (ω y x : ℂ) • W y Ψ‖ ^ 2 =
      η x x / 2 := by
  rw [h.generator_apply hω, add_sub_cancel_right, W.norm_apply_apply hω, h.norm_generator_sq hω]

end WeylSystem

end QuantumMechanics
