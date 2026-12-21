/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import PhyslibFrontier.QuantumMechanics.WeylSystem.VacuumProjection
public import PhyslibFrontier.SpaceAndTime.Space.VacuumCovariance
/-!

# Quasi-free states of a Weyl system

## i. Overview

In the ground state of a harmonic oscillator, position and momentum are Gaussian random variables.
Quasi-free states, also called Gaussian states, are the states of a bosonic system with this
property. They include the vacuum of a free field, squeezed states and free thermal states.

Let `W` be a Weyl system on a Hilbert space, for the symplectic form `ω` on the phase space `V`. A
state `Ψ` is quasi-free with covariance `η` if the Weyl operators have Gaussian expectation values,
`⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}`
for every phase-space vector `y`. Here `η` is a real bilinear form on `V`. Only its values `η(y, y)`
enter. For `y = 0` the condition says that `Ψ` is normalised. Let `φ(y)` be the field operator that
generates `t ↦ W(t y)`. Then `⟨Ψ, W(t y) Ψ⟩ = e^{-t² η(y, y)/4}` is the characteristic function of
a Gaussian distribution of `φ(y)`, with mean `0` and variance `η(y, y)/2`. This file does not use
field operators.

The covariance fixes every correlation of Weyl operators: the overlap of `W(x) Ψ` and `W(y) Ψ` is
`e^{iω(x, y)/2} e^{-η(y - x, y - x)/4}`. It also has to be nonnegative, `η(y, y) ≥ 0`, because the
expectation value of a unitary operator is at most `1` in absolute value.

The covariance also fixes the two-point function `⟨Ψ, φ(x) φ(y) Ψ⟩ = (η(x, y) + η(y, x))/4 +
iω(x, y)/2`. Here it is stated as a limit of difference quotients of Weyl operators. The
Cauchy–Schwarz inequality then gives the Robertson–Schrödinger uncertainty relation
`((η(x, y) + η(y, x))/2)² + ω(x, y)² ≤ η(x, x) η(y, y)`. So the fluctuations of two fields that do
not commute cannot both be small. The vacuum saturates the bound for each position and its
momentum.

A Bogoliubov transformation is a linear change of phase-space coordinates `S` that preserves the
symplectic form. It turns the Weyl system `W` into the Weyl system `y ↦ W(S y)`. A state that is
quasi-free for the new system is also quasi-free for `W`, with the covariance
`η(S⁻¹ y, S⁻¹ y)`.

The examples are for `n` harmonic oscillators, with phase space `ℝⁿ × ℝⁿ`. Their vacuum, the state
in which every oscillator is in its ground state, is quasi-free with the vacuum covariance
`η((q, p), (q', p')) = q·q' + p·p'` of `Space.vacuumCovariance`. Applying a Bogoliubov
transformation `S` to it gives a squeezed vacuum, with covariance `η(S⁻¹ y, S⁻¹ y)`.

## ii. Key results

- `WeylSystem.IsQuasiFree` : a state is quasi-free with covariance `η`.
- `WeylSystem.IsQuasiFree.norm_eq_one` : a quasi-free state is normalised.
- `WeylSystem.IsQuasiFree.apply_self_nonneg` : the covariance is nonnegative.
- `WeylSystem.IsQuasiFree.apply_self_eq` : the state fixes its covariance.
- `WeylSystem.IsQuasiFree.inner_apply_apply` : the covariance fixes the overlaps of `W(x) Ψ` and
  `W(y) Ψ`.
- `WeylSystem.IsQuasiFree.tendsto_inner_apply_smul_sub_apply_smul_sub` : the two-point function.
- `WeylSystem.IsQuasiFree.robertson_schrodinger_uncertainty` : the Robertson–Schrödinger
  uncertainty relation.
- `WeylSystem.IsQuasiFree.heisenberg_uncertainty` : Heisenberg's uncertainty relation.
- `WeylSystem.IsQuasiFree.comp` : quasi-free states in other phase-space coordinates.
- `WeylSystem.IsQuasiFree.of_comp` : Bogoliubov transformations of quasi-free states.
- `WeylSystem.exists_isQuasiFree_vacuumCovariance` : every regular Weyl system of `ℝⁿ × ℝⁿ` has a
  quasi-free vacuum.
- `WeylSystem.exists_isQuasiFree_vacuumCovariance_compl₁₂` : it also has a squeezed vacuum for
  every Bogoliubov transformation.

## iii. Table of contents

- A. Quasi-free states
- B. Properties of the covariance
- C. The two-point function and the uncertainty relation
- D. Bogoliubov transformations
- E. Examples: the vacuum and squeezed vacua

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors, formula (9.70) and Theorem 9.3),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open Complex Filter Topology
open scoped InnerProductSpace

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {ω : LinearMap.BilinForm ℝ V}
variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. Quasi-free states

-/

/-- A state `Ψ` of a Weyl system on a Hilbert space is quasi-free with covariance `η` if the Weyl
operators `W(y)` have the Gaussian expectation values `⟨Ψ, W(y) Ψ⟩ = e^{-η(y, y)/4}` for every
phase-space vector `y`. Here `η` is a real bilinear form on phase space. These states are also
called Gaussian states. -/
def IsQuasiFree (W : WeylSystem ω (H →L[ℂ] H)) (η : LinearMap.BilinForm ℝ V) (Ψ : H) : Prop :=
  ∀ y, ⟪Ψ, W y Ψ⟫_ℂ = cexp (-(η y y : ℂ) / 4)

variable {W : WeylSystem ω (H →L[ℂ] H)} {η : LinearMap.BilinForm ℝ V} {Ψ : H}

/-!

## B. Properties of the covariance

-/

/-- A quasi-free state is normalised. This is the condition `⟨Ψ, W(0) Ψ⟩ = 1` at the origin of
phase space, as `W(0)` is the identity. -/
lemma IsQuasiFree.norm_eq_one (h : W.IsQuasiFree η Ψ) : ‖Ψ‖ = 1 := by
  have h0 := h 0
  rw [apply_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    inner_self_eq_norm_sq_to_K] at h0
  have h1 : ‖Ψ‖ ^ 2 = 1 := by exact_mod_cast (by simpa using h0 : ((‖Ψ‖ : ℂ)) ^ 2 = 1)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg Ψ) two_ne_zero).1 h1

/-- For an antisymmetric form `ω`, the covariance of a quasi-free state is nonnegative,
`η(y, y) ≥ 0`. The Weyl operator `W(y)` is unitary and the state is normalised. So the expectation
value `e^{-η(y, y)/4}` is at most `1`. -/
lemma IsQuasiFree.apply_self_nonneg (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (y : V) :
    0 ≤ η y y := by
  have hle : ‖⟪Ψ, W y Ψ⟫_ℂ‖ ≤ 1 := by
    simpa [W.norm_apply_apply hω, h.norm_eq_one] using norm_inner_le_norm (𝕜 := ℂ) Ψ (W y Ψ)
  rw [h y, norm_exp] at hle
  have hre : (-(η y y : ℂ) / 4).re = -(η y y) / 4 := by simp
  rw [hre, Real.exp_le_one_iff] at hle
  linarith

/-- A quasi-free state fixes its covariance: if the state `Ψ` is quasi-free with the covariances `η`
and `η'`, then `η(y, y) = η'(y, y)` for every phase-space vector `y`. -/
lemma IsQuasiFree.apply_self_eq {η' : LinearMap.BilinForm ℝ V} (h : W.IsQuasiFree η Ψ)
    (h' : W.IsQuasiFree η' Ψ) (y : V) : η y y = η' y y := by
  have hy := (h y).symm.trans (h' y)
  have hreal (a : ℝ) : cexp (-(a : ℂ) / 4) = ((Real.exp (-a / 4) : ℝ) : ℂ) := by
    rw [ofReal_exp]
    push_cast
    rfl
  rw [hreal, hreal, ofReal_inj, Real.exp_eq_exp] at hy
  linarith

/-- The covariance of a quasi-free state `Ψ` fixes all overlaps of the states `W(x) Ψ`:
`⟨W(x) Ψ, W(y) Ψ⟩ = e^{iω(x, y)/2} e^{-η(y - x, y - x)/4}` for phase-space vectors `x` and `y`.
So it fixes the correlations of all superpositions of Weyl operators, by
`WeylSystem.norm_linearCombination_apply_eq`. -/
lemma IsQuasiFree.inner_apply_apply (h : W.IsQuasiFree η Ψ) (x y : V) :
    ⟪W x Ψ, W y Ψ⟫_ℂ = cexp (I * ω x y / 2) * cexp (-(η (y - x) (y - x) : ℂ) / 4) := by
  rw [W.inner_apply_apply, h]

/-!

## C. The two-point function and the uncertainty relation

-/

/-- The overlap of the differences `W(t x) Ψ - Ψ` and `W(t y) Ψ - Ψ` between the displaced states
and a quasi-free state `Ψ`, for phase-space vectors `x`, `y` and a real `t`, written with the
covariance `η`. Every exponent is `t²` times a constant, which makes the limit `t → 0` easy to
take. -/
lemma IsQuasiFree.inner_apply_smul_sub_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x y : V) (t : ℝ) :
    ⟪W (t • x) Ψ - Ψ, W (t • y) Ψ - Ψ⟫_ℂ =
      cexp (t ^ 2 * (I * ω x y / 2 + (η x y + η y x - η x x - η y y) / 4)) -
        cexp (t ^ 2 * (-η x x / 4)) - cexp (t ^ 2 * (-η y y / 4)) + 1 := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right, h.inner_apply_apply,
    inner_apply_eq_inner_apply_neg, h, h, inner_self_eq_norm_sq_to_K, h.norm_eq_one, ← exp_add]
  simp only [map_sub, map_smul, map_neg, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.neg_apply, smul_eq_mul, neg_neg, mul_neg]
  push_cast
  ring_nf

/-- The two-point function of a quasi-free state `Ψ`, as a limit of difference quotients. Write
`W(t x) = e^{itφ(x)}` with the field operator `φ(x)`. Then `(W(t x) Ψ - Ψ) / t` tends to `iφ(x) Ψ`
as `t → 0`, so the overlap below tends to `⟨φ(x) Ψ, φ(y) Ψ⟩ = ⟨Ψ, φ(x) φ(y) Ψ⟩`. Its limit is
`(η(x, y) + η(y, x))/4 + iω(x, y)/2`. The real part is the symmetrised covariance of the two
fields. The imaginary part is half of `ω(x, y)`, from the commutator `[φ(x), φ(y)] = iω(x, y)`. -/
lemma IsQuasiFree.tendsto_inner_apply_smul_sub_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x y : V) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • ⟪W (t • x) Ψ - Ψ, W (t • y) Ψ - Ψ⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) := by
  set α : ℂ := I * ω x y / 2 + (η x y + η y x - η x x - η y y) / 4
  have hexp (c : ℂ) : HasDerivAt (fun u : ℝ => cexp (u * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp
  have hF := ((((hexp α).sub (hexp (-η x x / 4))).sub (hexp (-η y y / 4))).add_const 1)
  have hsq : Tendsto (fun t : ℝ => t ^ 2) (𝓝[≠] 0) (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using
      ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht => pow_ne_zero 2 ht⟩
  refine (((hasDerivAt_iff_tendsto_slope_zero.1 hF).comp hsq).congr fun t => ?_).trans
    (le_of_eq (congrArg 𝓝 ?_))
  · simp [h.inner_apply_smul_sub_apply_smul_sub, α]
  · simp only [α]
    ring

/-- The **Robertson–Schrödinger uncertainty relation** for a quasi-free state, with an antisymmetric
form `ω` and phase-space vectors `x` and `y`. The fields `φ(x)` and `φ(y)` have the variances
`η(x, x)/2` and `η(y, y)/2`, the symmetrised covariance `(η(x, y) + η(y, x))/4` and the commutator
`[φ(x), φ(y)] = iω(x, y)`. The relation says that the product of the variances is at least the
square of the covariance plus `ω(x, y)²/4`. Multiplied by `4`, this is the inequality below. It
follows from the Cauchy–Schwarz inequality for the differences `W(t x) Ψ - Ψ` and `W(t y) Ψ - Ψ`
between the displaced states and `Ψ`, in the limit `t → 0` of
`tendsto_inner_apply_smul_sub_apply_smul_sub`. -/
lemma IsQuasiFree.robertson_schrodinger_uncertainty (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt)
    (x y : V) :
    ((η x y + η y x) / 2) ^ 2 + ω x y ^ 2 ≤ η x x * η y y := by
  have hle (t : ℝ) : ‖(t ^ 2)⁻¹ • ⟪W (t • x) Ψ - Ψ, W (t • y) Ψ - Ψ⟫_ℂ‖ ^ 2 ≤
      ‖(t ^ 2)⁻¹ • ⟪W (t • x) Ψ - Ψ, W (t • x) Ψ - Ψ⟫_ℂ‖ *
        ‖(t ^ 2)⁻¹ • ⟪W (t • y) Ψ - Ψ, W (t • y) Ψ - Ψ⟫_ℂ‖ := by
    simp only [norm_smul, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (W (t • x) Ψ - Ψ) (W (t • y) Ψ - Ψ)
    have hcs2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    calc _ = ‖(t ^ 2)⁻¹‖ ^ 2 * ‖⟪W (t • x) Ψ - Ψ, W (t • y) Ψ - Ψ⟫_ℂ‖ ^ 2 := by ring
      _ ≤ ‖(t ^ 2)⁻¹‖ ^ 2 * (‖W (t • x) Ψ - Ψ‖ * ‖W (t • y) Ψ - Ψ‖) ^ 2 := by gcongr
      _ = _ := by ring
  have hlim := le_of_tendsto_of_tendsto'
    ((h.tendsto_inner_apply_smul_sub_apply_smul_sub x y).norm.pow 2)
    ((h.tendsto_inner_apply_smul_sub_apply_smul_sub x x).norm.mul
      (h.tendsto_inner_apply_smul_sub_apply_smul_sub y y).norm) hle
  have hself (z : V) : ‖(η z z + η z z : ℂ) / 4 + I * ω z z / 2‖ = η z z / 2 := by
    rw [hω.self_eq_zero z]
    have : (η z z + η z z : ℂ) / 4 + I * ((0 : ℝ) : ℂ) / 2 = ((η z z / 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [this, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [h.apply_self_nonneg hω z])]
  rw [hself, hself, Complex.sq_norm, normSq_apply] at hlim
  have hre : ((η x y + η y x : ℂ) / 4 + I * ω x y / 2).re = (η x y + η y x) / 4 := by simp
  have him : ((η x y + η y x : ℂ) / 4 + I * ω x y / 2).im = ω x y / 2 := by simp
  rw [hre, him] at hlim
  nlinarith [hlim]

/-- **Heisenberg's uncertainty relation** for a quasi-free state, with an antisymmetric form `ω`:
`|ω(x, y)| ≤ √η(x, x) √η(y, y)` for phase-space vectors `x` and `y`. In terms of the fields it reads
`Δφ(x) Δφ(y) ≥ |ω(x, y)|/2`, with the standard deviations `Δφ(x) = √(η(x, x)/2)`. The vacuum of
`exists_isQuasiFree_vacuumCovariance` saturates it for a position and its conjugate momentum, where
`ω(x, y) = η(x, x) = η(y, y) = 1`. Dereziński's Theorem 9.3(2) states a weaker bound, with an extra
factor `2` on the right. -/
lemma IsQuasiFree.heisenberg_uncertainty (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    |ω x y| ≤ √(η x x) * √(η y y) := by
  rw [← Real.sqrt_mul (h.apply_self_nonneg hω x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    nlinarith [h.robertson_schrodinger_uncertainty hω x y, sq_nonneg ((η x y + η y x) / 2)])

/-!

## D. Bogoliubov transformations

-/

/-- A quasi-free state stays quasi-free in other linear coordinates on phase space. Let `f` be a
linear map from a space `V'` with form `ω'` to the phase space `V`, which preserves the forms. If
`Ψ` is quasi-free for `W` with covariance `η`, then it is quasi-free for the Weyl system
`y ↦ W(f(y))` with covariance `η(f(y), f(y))`. -/
lemma IsQuasiFree.comp {V' : Type*} [AddCommGroup V'] [Module ℝ V']
    {ω' : LinearMap.BilinForm ℝ V'} (h : W.IsQuasiFree η Ψ) (f : V' →ₗ[ℝ] V)
    (hf : ∀ x y, ω (f x) (f y) = ω' x y) : (W.comp f hf).IsQuasiFree (η.compl₁₂ f f) Ψ :=
  fun y => by simpa using h (f y)

/-- A Bogoliubov transformation of a quasi-free state. Let `S` be an invertible linear map of phase
space that preserves the symplectic form. Let `Ψ` be quasi-free with covariance `η` for the
transformed Weyl system `y ↦ W(S y)`. Then `Ψ` is quasi-free for `W` itself, with the transformed
covariance `η(S⁻¹ y, S⁻¹ y)`. -/
lemma IsQuasiFree.of_comp (S : V ≃ₗ[ℝ] V) (hS : ∀ x y, ω (S x) (S y) = ω x y)
    (h : (W.comp S.toLinearMap hS).IsQuasiFree η Ψ) :
    W.IsQuasiFree (η.compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) Ψ :=
  fun y => by simpa using h (S.symm y)

/-!

## E. Examples: the vacuum and squeezed vacua

-/

/-- Every regular Weyl system of the phase space `ℝⁿ × ℝⁿ`, on a nonzero Hilbert space, has a
quasi-free vacuum: a state `Ω` with the vacuum covariance `Space.vacuumCovariance`, so
`⟨Ω, W(q, p) Ω⟩ = e^{-(q² + p²)/4}`. This is the state in which every oscillator is in its ground
state, found by `WeylSystem.exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm`. -/
lemma exists_isQuasiFree_vacuumCovariance {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} [Nontrivial H] (hW : W.IsRegular) :
    ∃ Ω : H, W.IsQuasiFree (Space.vacuumCovariance n) Ω := by
  obtain ⟨Ω, -, h⟩ := exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm hW
  refine ⟨Ω, fun x => ?_⟩
  rw [h, Space.vacuumCovariance_apply_self]
  push_cast
  rfl

/-- Every regular Weyl system of the phase space `ℝⁿ × ℝⁿ`, on a nonzero Hilbert space, has a
squeezed vacuum for every Bogoliubov transformation `S`. This is a quasi-free state with the
covariance `η(y, y) = ‖S⁻¹ y‖²`, the vacuum covariance after `S`. For one oscillator and
`S(q, p) = (e^r q, e^{-r} p)` with a real `r`, the covariance is `e^{-2r} q² + e^{2r} p²`. For
`r > 0` the fluctuations of the position are squeezed below those of the vacuum, at the cost of
larger fluctuations of the momentum. The state is the vacuum of the transformed Weyl system
`y ↦ W(S y)`. -/
lemma exists_isQuasiFree_vacuumCovariance_compl₁₂ {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} [Nontrivial H] (hW : W.IsRegular)
    (S : (Space n × Space n) ≃ₗ[ℝ] (Space n × Space n))
    (hS : ∀ x y, Space.symplecticForm n (S x) (S y) = Space.symplecticForm n x y) :
    ∃ Ψ : H, W.IsQuasiFree
      ((Space.vacuumCovariance n).compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) Ψ := by
  obtain ⟨Ψ, h⟩ := exists_isQuasiFree_vacuumCovariance (hW.comp S.toLinearMap hS)
  exact ⟨Ψ, h.of_comp S hS⟩

end WeylSystem

end QuantumMechanics
