/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.QFT.PerturbationTheory.WickContraction.IsFull
public import Physlib.QuantumMechanics.HilbertSpaces.Basic
public import PhyslibFrontier.Mathematics.ForMathlib.LinearAlgebra.BilinearForm.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.WickContraction.ExtractEquiv
public import PhyslibFrontier.QuantumMechanics.WeylSystem.Generator
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsUnitarilyEquivalent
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
enter. For `y = 0` the condition says that `Ψ` is normalised. Let `Φ(y)` be the field operator that
generates `t ↦ W(t y)`, `WeylSystem.generator`. Then `⟨Ψ, W(t y) Ψ⟩ = e^{-t² η(y, y)/4}` is the
characteristic function of a Gaussian distribution of `Φ(y)`, with mean `0` and variance
`η(y, y)/2`.

The covariance fixes every correlation of Weyl operators: the overlap of `W(x) Ψ` and `W(y) Ψ` is
`e^{iω(x, y)/2} e^{-η(y - x, y - x)/4}`. It also has to be nonnegative, `η(y, y) ≥ 0`, because the
expectation value of a unitary operator is at most `1` in absolute value.

The covariance also fixes the two-point function `⟨Φ(x) Ψ, Φ(y) Ψ⟩ = (η(x, y) + η(y, x))/4 +
iω(x, y)/2`, formally `⟨Ψ, Φ(x) Φ(y) Ψ⟩`. It is first found as a limit of difference quotients
of Weyl operators. The Cauchy–Schwarz inequality then gives the Robertson–Schrödinger uncertainty
relation `((η(x, y) + η(y, x))/2)² + ω(x, y)² ≤ η(x, x) η(y, y)`. So the fluctuations of two
fields that do not commute cannot both be small. The vacuum saturates the bound for each position
and its momentum.

The displaced states move continuously, `‖W(t x) Ψ - Ψ‖² = 2(1 - e^{-t² η(x, x)/4})`. Call `Ψ`
cyclic if the superpositions of the states `W(y) Ψ` are dense. A Weyl system with a cyclic
quasi-free state is then regular, so it has field operators by Stone's theorem. In particular an
irreducible Weyl system with a quasi-free state is regular.

The difference-quotient limits of the two-point function also show that a quasi-free state lies in
the domain of every field operator `Φ(x)`. This holds even when `Ψ` is not cyclic and regularity is
not known. So the two-point function holds for the field
operators themselves, not just as a limit. The fields have mean `⟨Ψ, Φ(x) Ψ⟩ = 0` and variance
`‖Φ(x) Ψ‖² = η(x, x)/2`.

Wick's rule says that in a Gaussian state the two-point function determines all higher
correlations. For the Weyl operators, `⟨Ψ, W(x₁) ⋯ W(xₙ) Ψ⟩` is the product of the one-point
functions `⟨Ψ, W(xᵢ) Ψ⟩` times one factor `e^{-G(xᵢ, xⱼ)}` for each pair `i < j`, with the two-point
function `G(x, y) = (η(x, y) + η(y, x))/4 + iω(x, y)/2`.

The same rule holds for the field operators. Every product `Φ(x₁) ⋯ Φ(xₙ)` is defined on a
quasi-free state. Its expectation value is the sum over all pairings of the `n` fields, where each
pairing contributes the product of the two-point functions of its pairs. For an odd number of fields
there is no pairing, so the moment vanishes. For four fields there are three pairings. With the
two-point function `G`, the moment `⟨Ψ, Φ(x₁) Φ(x₂) Φ(x₃) Φ(x₄) Ψ⟩` is
`G(x₁, x₂) G(x₃, x₄) + G(x₁, x₃) G(x₂, x₄) + G(x₁, x₄) G(x₂, x₃)`.

A Bogoliubov transformation is a linear change of phase-space coordinates `S` that preserves the
symplectic form. It turns the Weyl system `W` into the Weyl system `y ↦ W(S y)`. A state that is
quasi-free for the new system is also quasi-free for `W`, with the covariance
`η(S⁻¹ y, S⁻¹ y)`.

The covariance of a cyclic quasi-free state fixes the whole representation. Two Weyl systems with
cyclic quasi-free states of the same covariance are unitarily equivalent, by a unitary operator that
maps one state to the other. This is the uniqueness of the Gelfand–Naimark–Segal representation.
So a Bogoliubov transformation `S` that turns one cyclic quasi-free state into another is carried
out by a unitary operator `U`, with `U W(x) = W(S x) U`. When `S` keeps the covariance, `U` leaves
the state unchanged.

The examples are for `n` harmonic oscillators, with phase space `ℝⁿ × ℝⁿ`. Their vacuum, the state
in which every oscillator is in its ground state, is quasi-free with the vacuum covariance
`η((q, p), (q', p')) = q·q' + p·p'` of `Space.vacuumCovariance`. Applying a Bogoliubov
transformation `S` to it gives a squeezed vacuum, with covariance `η(S⁻¹ y, S⁻¹ y)`. In an
irreducible Weyl system the squeeze operator, a unitary operator `U` with `U W(x) = W(S x) U`, maps
the vacuum to a squeezed vacuum.

## ii. Key results

- `WeylSystem.IsQuasiFree` : a state is quasi-free with covariance `η`.
- `WeylSystem.IsQuasiFree.norm_eq_one` : a quasi-free state is normalised.
- `WeylSystem.IsQuasiFree.ne_zero` : a quasi-free state is not zero.
- `WeylSystem.IsQuasiFree.apply_self_nonneg` : the covariance is nonnegative.
- `WeylSystem.IsQuasiFree.apply_self_eq` : the state fixes its covariance.
- `WeylSystem.IsQuasiFree.inner_apply_apply` : the covariance fixes the overlaps of `W(x) Ψ` and
  `W(y) Ψ`.
- `WeylSystem.IsQuasiFree.tendsto_inner_apply_smul_sub_apply_smul_sub` : the two-point function,
  as a limit.
- `WeylSystem.IsQuasiFree.robertson_schrodinger_uncertainty` : the Robertson–Schrödinger
  uncertainty relation.
- `WeylSystem.IsQuasiFree.heisenberg_uncertainty` : Heisenberg's uncertainty relation.
- `WeylSystem.IsQuasiFree.norm_apply_smul_sub_sq` : the distance of `W(t x) Ψ` from `Ψ`.
- `WeylSystem.IsQuasiFree.continuous_apply_smul_apply` : `W(t x) Ψ` depends continuously on `t`.
- `WeylSystem.IsQuasiFree.isRegular` : a Weyl system with a cyclic quasi-free state is regular.
- `WeylSystem.IsQuasiFree.isRegular_of_isIrreducible` : an irreducible Weyl system with a
  quasi-free state is regular.
- `WeylSystem.IsQuasiFree.mem_domain_generator` : a quasi-free state is in the domain of every
  field operator.
- `WeylSystem.IsQuasiFree.inner_generator_eq_zero` : the fields have mean zero.
- `WeylSystem.IsQuasiFree.inner_generator_generator` : the two-point function of the fields.
- `WeylSystem.IsQuasiFree.norm_generator_sq` : the variance of a field.
- `WeylSystem.IsQuasiFree.inner_apply_mul_apply` : the two-point correlation of Weyl operators.
- `WeylSystem.IsQuasiFree.wick_rule_weyl` : Wick's rule for products of Weyl operators.
- `WeylSystem.IsQuasiFree.mem_domain_prod_generator` : products of field operators are defined on a
  quasi-free state.
- `WeylSystem.IsQuasiFree.inner_apply_prod_generator` : the correlation of a Weyl operator with a
  product of field operators, as a sum over Wick contractions.
- `WeylSystem.IsQuasiFree.wick_rule` : Wick's rule for the moments of the fields.
- `WeylSystem.IsQuasiFree.inner_prod_generator_eq_zero_of_odd` : odd moments vanish.
- `WeylSystem.IsQuasiFree.comp` : quasi-free states in other phase-space coordinates.
- `WeylSystem.IsQuasiFree.of_comp` : Bogoliubov transformations of quasi-free states.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv` : cyclic quasi-free states of the same
  covariance are related by a unitary operator that turns one Weyl system into the other.
- `WeylSystem.IsQuasiFree.isUnitarilyEquivalent` : Weyl systems with cyclic quasi-free states of
  the same covariance are unitarily equivalent.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv_apply_comp` : a Bogoliubov transformation
  between cyclic quasi-free states is carried out by a unitary operator.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv_apply_eq_self` : a Bogoliubov transformation
  that keeps the covariance is carried out by a unitary operator that leaves the state unchanged.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv_apply_comp_of_isIrreducible` : the same for
  irreducible Weyl systems, without assuming cyclic states.
- `WeylSystem.exists_isQuasiFree_vacuumCovariance` : every regular Weyl system of `ℝⁿ × ℝⁿ` has a
  quasi-free vacuum.
- `WeylSystem.exists_isQuasiFree_vacuumCovariance_compl₁₂` : it also has a squeezed vacuum for
  every Bogoliubov transformation.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv_isQuasiFree_vacuumCovariance_compl₁₂` : the
  squeeze operator maps the vacuum to a squeezed vacuum.

## iii. Table of contents

- A. Quasi-free states
- B. Properties of the covariance
- C. The two-point function and the uncertainty relation
- D. Quasi-free representations are regular
- E. Field operators: mean, two-point function and variance
- F. Wick's rule for Weyl operators
- G. Wick's rule for field operators
- H. Bogoliubov transformations
- I. The covariance fixes the representation
- J. Examples: the vacuum and squeezed vacua

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors, formula (9.70), Theorem 9.1 on regularity,
  Theorem 9.2 on the moments as sums over pairings, and Theorem 9.3),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.3 (the field operators of a regular representation, defined with Stone's
  theorem), https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS3. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.4, Theorem 3.5 (Bogoliubov transformations, which turn the Weyl operators
  `W(y)` into `W(S y)` for a linear map `S` that preserves the symplectic form). Dereziński spells
  the name Bogolubov. https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.Thmtheorem5.
  [ref: derezinski2006]
* O. Bratteli, D. W. Robinson, Operator Algebras and Quantum Statistical Mechanics 1,
  Section 2.3.3, Theorem 2.3.16 (the Gelfand–Naimark–Segal representation of a state, unique up to
  unitary equivalence). [ref: bratteli_robinson_1]
* Wikipedia contributors, Gelfand–Naimark–Segal construction, section The GNS construction (two
  representations with cyclic vectors that give the same state are unitarily equivalent).
  <https://en.wikipedia.org/wiki/Gelfand%E2%80%93Naimark%E2%80%93Segal_construction#The_GNS_construction>.
  [ref: wikipedia_gns_construction]
* Wikipedia contributors, Squeeze operator (a unitary operator that maps the vacuum to a squeezed
  vacuum). <https://en.wikipedia.org/wiki/Squeeze_operator>. [ref: wikipedia_squeeze_operator]
* M. Reed, B. Simon, Methods of Modern Mathematical Physics I: Functional Analysis,
  Section VIII.4 (Stone's theorem). [ref: Reed1972]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175 (Stone's theorem),
  https://doi.org/10.1073/pnas.16.2.172 [ref: stone_1930]
* W. Heisenberg, Über den anschaulichen Inhalt der quantentheoretischen Kinematik und Mechanik,
  Z. Phys. 43 (1927), 172–198, Section 1, equation (1), p. 175 (the uncertainty relation for
  position and momentum). English translation, The Actual Content of Quantum Theoretical
  Kinematics and Mechanics, NASA TM-77379 (1983), equation (1) on its page 5,
  https://ntrs.nasa.gov/api/citations/19840008978/downloads/19840008978.pdf#page=7.
  [ref: heisenberg_1927]
* H. P. Robertson, The Uncertainty Principle, Phys. Rev. 34 (1929), 163–164 (the uncertainty
  relation for any two observables, with their commutator on the right),
  https://doi.org/10.1103/PhysRev.34.163 [ref: robertson1929uncertainty]
* E. Schrödinger, Zum Heisenbergschen Unschärfeprinzip, Sitzungsberichte der Preussischen Akademie
  der Wissenschaften, Physikalisch-mathematische Klasse (1930), 296–303 (the stronger relation
  with the covariance of the two observables). English translation by A. Angelow and
  M.-C. Batoni, About Heisenberg Uncertainty Relation, Section 1, equation (9),
  https://arxiv.org/pdf/quant-ph/9903100v3#page=4. [ref: schrodinger1930heisenberg]
* Wikipedia contributors, Uncertainty principle, section Mathematical formalism (the Robertson
  and the Robertson–Schrödinger uncertainty relations).
  <https://en.wikipedia.org/wiki/Uncertainty_principle#Mathematical_formalism>.
  [ref: wikipedia_uncertainty_principle]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 12 (the uncertainty principle).
  [ref: hall2013quantum]
* G. C. Wick, The Evaluation of the Collision Matrix, Phys. Rev. 80 (1950), 268–272. Wick's rule
  is named after this paper. Its abstract on p. 268 announces an algebraic theorem that simplifies
  Dyson's reduction of the S-matrix to a sum over Feynman graphs.
  https://journals.aps.org/pr/abstract/10.1103/PhysRev.80.268. [ref: wick_1950]
* Wikipedia contributors, Wick's theorem, section Statement of the theorem (Wick's theorem, which
  writes a product of creation and annihilation operators as a sum of normal-ordered products
  with contractions). <https://en.wikipedia.org/wiki/Wick%27s_theorem#Statement_of_the_theorem>.
  [ref: wikipedia_wicks_theorem]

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

/-- A quasi-free state is not the zero vector, since it is normalised. -/
lemma IsQuasiFree.ne_zero (h : W.IsQuasiFree η Ψ) : Ψ ≠ 0 :=
  norm_ne_zero_iff.1 (by simp [h.norm_eq_one])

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
`W(t x) = e^{itΦ(x)}` with the field operator `Φ(x)`. Then `(W(t x) Ψ - Ψ) / t` tends to `iΦ(x) Ψ`
as `t → 0`, so the overlap below tends to `⟨Φ(x) Ψ, Φ(y) Ψ⟩`. Formally this is
`⟨Ψ, Φ(x) Φ(y) Ψ⟩`. Its limit is `(η(x, y) + η(y, x))/4 + iω(x, y)/2`. The real part is the
symmetrised covariance of the two fields. The imaginary part is half of `ω(x, y)`, from the
commutator `[Φ(x), Φ(y)] = iω(x, y)`. Section E shows that `Φ(x) Ψ` exists, and writes this limit
with the field operators. -/
lemma IsQuasiFree.tendsto_inner_apply_smul_sub_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x y : V) :
    Tendsto (fun t : ℝ => (t ^ 2)⁻¹ • ⟪W (t • x) Ψ - Ψ, W (t • y) Ψ - Ψ⟫_ℂ) (𝓝[≠] 0)
      (𝓝 ((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) := by
  set α : ℂ := I * ω x y / 2 + (η x y + η y x - η x x - η y y) / 4
  have hd (c : ℂ) : HasDerivAt (fun u : ℝ => exp (u * c)) c 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const c).cexp
  have hF := ((((hd α).sub (hd (-η x x / 4))).sub (hd (-η y y / 4))).add_const 1)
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
form `ω` and phase-space vectors `x` and `y`. The fields `Φ(x)` and `Φ(y)` have the variances
`η(x, x)/2` and `η(y, y)/2`, the symmetrised covariance `(η(x, y) + η(y, x))/4` and the commutator
`[Φ(x), Φ(y)] = iω(x, y)`. The relation says that the product of the variances is at least the
square of the covariance plus `ω(x, y)²/4`. Multiplied by `4`, this is the inequality below. It
follows from the Cauchy–Schwarz inequality for the differences `W(t x) Ψ - Ψ` and `W(t y) Ψ - Ψ`
between the displaced states and `Ψ`, in the limit `t → 0` of
`tendsto_inner_apply_smul_sub_apply_smul_sub`. Robertson (1929) proved the relation without the
covariance term, and Schrödinger (1930) added that term. -/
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
`ΔΦ(x) ΔΦ(y) ≥ |ω(x, y)|/2`, with the standard deviations `ΔΦ(x) = √(η(x, x)/2)`. The vacuum of
`exists_isQuasiFree_vacuumCovariance` saturates it for a position and its conjugate momentum, where
`ω(x, y) = η(x, x) = η(y, y) = 1`. Dereziński's Theorem 9.3(2) states a weaker bound, with an extra
factor `2` on the right. Heisenberg (1927) introduced the relation for a position and its momentum.
Robertson (1929) proved it for any two observables, with their commutator on the right. -/
lemma IsQuasiFree.heisenberg_uncertainty (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x y : V) :
    |ω x y| ≤ √(η x x) * √(η y y) := by
  rw [← Real.sqrt_mul (h.apply_self_nonneg hω x), ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    nlinarith [h.robertson_schrodinger_uncertainty hω x y, sq_nonneg ((η x y + η y x) / 2)])

/-!

## D. Quasi-free representations are regular

-/

/-- For an antisymmetric form `ω`, the displaced state `W(t x) Ψ` of a quasi-free state `Ψ` with
covariance `η` is at the distance `‖W(t x) Ψ - Ψ‖ = √(2(1 - e^{-t² η(x, x)/4}))` from `Ψ`, for a
phase-space vector `x` and a real `t`. The distance tends to `0` as `t → 0`. -/
lemma IsQuasiFree.norm_apply_smul_sub_sq (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x : V) (t : ℝ) :
    ‖W (t • x) Ψ - Ψ‖ ^ 2 = 2 * (1 - Real.exp (-(t ^ 2 * η x x) / 4)) := by
  have hinner := h.inner_apply_smul_sub_apply_smul_sub x x t
  rw [inner_self_eq_norm_sq_to_K, hω.self_eq_zero x] at hinner
  have hzero : I * ((0 : ℝ) : ℂ) / 2 + ((η x x : ℂ) + η x x - η x x - η x x) / 4 = 0 := by
    push_cast
    ring
  refine Complex.ofReal_injective ?_
  push_cast
  refine hinner.trans ?_
  rw [hzero, mul_zero, Complex.exp_zero]
  ring_nf

/-- For an antisymmetric form `ω`, the displaced states `W(t x) Ψ` of a quasi-free state `Ψ`
depend continuously on the real parameter `t`, for every phase-space vector `x`. By the Weyl
relations `‖W(t x) Ψ - W(s x) Ψ‖ = ‖W((t - s) x) Ψ - Ψ‖`, which `norm_apply_smul_sub_sq` gives
explicitly. -/
lemma IsQuasiFree.continuous_apply_smul_apply (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x : V) :
    Continuous fun t : ℝ => W (t • x) Ψ := by
  refine continuous_iff_continuousAt.2 fun s => tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have hnorm (t : ℝ) : ‖W (t • x) Ψ - W (s • x) Ψ‖ =
      √(2 * (1 - Real.exp (-((t - s) ^ 2 * η x x) / 4))) := by
    rw [← h.norm_apply_smul_sub_sq hω, Real.sqrt_sq (norm_nonneg _),
      ← W.norm_apply_apply hω (s • x) (W ((t - s) • x) Ψ - Ψ), map_sub, ← mul_apply_eq_comp,
      W.apply_smul_mul_apply_smul hω, add_sub_cancel]
  simp only [hnorm]
  have hcont : Continuous fun t : ℝ => √(2 * (1 - Real.exp (-((t - s) ^ 2 * η x x) / 4))) := by
    fun_prop
  simpa using hcont.tendsto s

/-- **A quasi-free representation is regular.** Let `ω` be antisymmetric and let `Ψ` be a
quasi-free state that is cyclic: the superpositions `∑_y c_y W(y) Ψ`, with finitely many nonzero
complex coefficients `c_y`, are dense. Then the Weyl system is regular. So it has field operators,
by Stone's theorem. The states `W(t x) Ψ` depend continuously on `t` by
`continuous_apply_smul_apply`, and `WeylSystem.isRegular_of_denseRange_linearCombination` extends
this to every state. This is Dereziński's Theorem 9.1. -/
lemma IsQuasiFree.isRegular (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) : W.IsRegular :=
  W.isRegular_of_denseRange_linearCombination hω hΨ (h.continuous_apply_smul_apply hω)

/-- For an antisymmetric form `ω`, an irreducible Weyl system with a quasi-free state is regular.
Every nonzero state of an irreducible Weyl system is cyclic, by
`WeylSystem.IsIrreducible.denseRange_linearCombination`. -/
lemma IsQuasiFree.isRegular_of_isIrreducible (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt)
    (hW : W.IsIrreducible) : W.IsRegular :=
  h.isRegular hω (hW.denseRange_linearCombination h.ne_zero)

/-!

## E. Field operators: mean, two-point function and variance

Here `Φ(x)` is the field operator `WeylSystem.generator`, defined by
`Φ(x) ψ = lim_{t → 0} (W(t x) ψ - ψ) / (i t)`. The results need no regularity of the Weyl system.

-/

/-- In a quasi-free state `Ψ`, the expectation value `⟨Ψ, W(t x) Ψ⟩ = e^{-t² η(x, x)/4}` is flat at
`t = 0`, for every phase-space vector `x`: `(⟨Ψ, W(t x) Ψ⟩ - 1) / t → 0` as `t → 0`. This
expectation value is the characteristic function of the distribution of the field `Φ(x)`. Its slope
at `t = 0` is `i` times the mean of `Φ(x)`, so this says that the mean is zero. -/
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

/-- The overlap of the difference quotients `(W(s x) Ψ - Ψ) / (i s)` and `(W(t x) Ψ - Ψ) / (i t)`
of a quasi-free state `Ψ`, at two times `s` and `t`, along a phase-space vector `x`. Write
`g(t) = ⟨Ψ, W(t x) Ψ⟩` for the expectation values, and `c = η(x, x)/2 + iω(x, x)/2`. Then the
overlap is `((g(s) - 1)/s) ((g(t) - 1)/t) + g(s) g(t) (e^{s t c} - 1)/(s t)`. It follows from the
overlap `⟨W(s x) Ψ, W(t x) Ψ⟩ = g(s) g(t) e^{s t c}` of the displaced states. -/
lemma IsQuasiFree.inner_smul_apply_smul_sub_smul_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x : V)
    (s t : ℝ) :
    ⟪((s : ℂ) * I)⁻¹ • (W (s • x) Ψ - Ψ), ((t : ℂ) * I)⁻¹ • (W (t • x) Ψ - Ψ)⟫_ℂ =
      (s⁻¹ • (⟪Ψ, W (s • x) Ψ⟫_ℂ - 1)) * (t⁻¹ • (⟪Ψ, W (t • x) Ψ⟫_ℂ - 1)) +
        ⟪Ψ, W (s • x) Ψ⟫_ℂ * ⟪Ψ, W (t • x) Ψ⟫_ℂ *
          ((s * t)⁻¹ • (cexp ((s * t : ℝ) * ((η x x : ℂ) / 2 + I * ω x x / 2)) - 1)) := by
  have hst : ⟪W (s • x) Ψ, W (t • x) Ψ⟫_ℂ = ⟪Ψ, W (s • x) Ψ⟫_ℂ * ⟪Ψ, W (t • x) Ψ⟫_ℂ *
      cexp ((s * t : ℝ) * ((η x x : ℂ) / 2 + I * ω x x / 2)) := by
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
  generalize ⟪Ψ, W (s • x) Ψ⟫_ℂ = A, ⟪Ψ, W (t • x) Ψ⟫_ℂ = B
  simp only [Complex.real_smul, ofReal_inv, ofReal_mul, RCLike.ofReal_one, one_pow, mul_inv, inv_I,
    mul_neg, map_neg, map_mul, map_inv₀, conj_ofReal, conj_I]
  ring_nf
  rw [I_sq]
  ring

/-- The overlap of the difference quotients `(W(s x) Ψ - Ψ) / (i s)` and `(W(t x) Ψ - Ψ) / (i t)`
of a quasi-free state `Ψ` with covariance `η`, along a phase-space vector `x`. It tends to
`η(x, x)/2 + iω(x, x)/2` as the two times `s` and `t` both tend to `0`. Here `ω` is the form of the
Weyl relations. For an antisymmetric form this is the variance `η(x, x)/2` of `Φ(x)`. Each term of
`inner_smul_apply_smul_sub_smul_apply_smul_sub` has a limit, by
`tendsto_inv_smul_inner_apply_smul_sub_one` and the derivative of `u ↦ e^{u c}` at `0`. -/
lemma IsQuasiFree.tendsto_inner_smul_apply_smul_sub_smul_apply_smul_sub (h : W.IsQuasiFree η Ψ)
    (x : V) :
    Tendsto (fun p : ℝ × ℝ => ⟪((p.1 : ℂ) * I)⁻¹ • (W (p.1 • x) Ψ - Ψ),
      ((p.2 : ℂ) * I)⁻¹ • (W (p.2 • x) Ψ - Ψ)⟫_ℂ) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0)
      (𝓝 ((η x x : ℂ) / 2 + I * ω x x / 2)) := by
  have hslope := h.tendsto_inv_smul_inner_apply_smul_sub_one x
  have hone : Tendsto (fun t : ℝ => ⟪Ψ, W (t • x) Ψ⟫_ℂ) (𝓝[≠] 0) (𝓝 1) := by
    have := ((tendsto_id.mono_left nhdsWithin_le_nhds).smul hslope).add_const 1
    rw [zero_smul, zero_add] at this
    refine this.congr' (eventually_nhdsWithin_of_forall fun t ht => ?_)
    rw [id, smul_smul, mul_inv_cancel₀ ht, one_smul, sub_add_cancel]
  have hmul : Tendsto (fun p : ℝ × ℝ => p.1 * p.2) (𝓝[≠] 0 ×ˢ 𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (continuous_mul.tendsto ((0 : ℝ), (0 : ℝ))).mono_left
        (prod_mono nhdsWithin_le_nhds nhdsWithin_le_nhds |>.trans (nhds_prod_eq).ge)
    · filter_upwards [prod_mem_prod self_mem_nhdsWithin self_mem_nhdsWithin] with p hp
      exact mul_ne_zero hp.1 hp.2
  have hd : HasDerivAt (fun u : ℝ => exp (u * ((η x x : ℂ) / 2 + I * ω x x / 2)))
      ((η x x : ℂ) / 2 + I * ω x x / 2) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const
      ((η x x : ℂ) / 2 + I * ω x x / 2)).cexp
  have hexp := (hasDerivAt_iff_tendsto_slope_zero.1 hd).comp hmul
  simp only [zero_add, ofReal_zero, zero_mul, Complex.exp_zero] at hexp
  have hlim := ((hslope.comp tendsto_fst).mul (hslope.comp tendsto_snd)).add
    (((hone.comp tendsto_fst).mul (hone.comp tendsto_snd)).mul hexp)
  rw [mul_zero, zero_add, one_mul, one_mul] at hlim
  exact hlim.congr fun p => (h.inner_smul_apply_smul_sub_smul_apply_smul_sub x p.1 p.2).symm

/-- A quasi-free state `Ψ` lies in the domain of the field operator `Φ(x)` for every phase-space
vector `x`. Its difference quotients `(W(t x) Ψ - Ψ) / (i t)` converge, by
`WeylSystem.mem_domain_generator_of_tendsto_inner`, since their overlaps converge. So the Gaussian
expectation values alone show that `Φ(x) Ψ` exists, without assuming the Weyl system regular. -/
lemma IsQuasiFree.mem_domain_generator (h : W.IsQuasiFree η Ψ) (x : V) :
    Ψ ∈ (W.generator x).domain :=
  W.mem_domain_generator_of_tendsto_inner x
    (h.tendsto_inner_smul_apply_smul_sub_smul_apply_smul_sub x)

/-- For a quasi-free state `Ψ` and a phase-space vector `x`, the difference quotients
`(W(t x) Ψ - Ψ) / (i t)` tend to `Φ(x) Ψ` as `t → 0`. -/
lemma IsQuasiFree.tendsto_smul_apply_smul_sub (h : W.IsQuasiFree η Ψ) (x : V) :
    Tendsto (fun t : ℝ => ((t : ℂ) * I)⁻¹ • (W (t • x) Ψ - Ψ)) (𝓝[≠] 0)
      (𝓝 (W.generator x ⟨Ψ, h.mem_domain_generator x⟩)) :=
  (W.mem_graph_generator_iff x _ _).1 ((W.generator x).mem_graph ⟨Ψ, h.mem_domain_generator x⟩)

/-- In a quasi-free state `Ψ` every field has mean zero, `⟨Ψ, Φ(x) Ψ⟩ = 0`, for every phase-space
vector `x`. The overlap of `Ψ` with the difference quotient `(W(t x) Ψ - Ψ) / (i t)` is
`(⟨Ψ, W(t x) Ψ⟩ - 1) / (i t)`. It tends to `0` by
`tendsto_inv_smul_inner_apply_smul_sub_one`, and also to `⟨Ψ, Φ(x) Ψ⟩`. -/
lemma IsQuasiFree.inner_generator_eq_zero (h : W.IsQuasiFree η Ψ) (x : V) :
    ⟪Ψ, W.generator x ⟨Ψ, h.mem_domain_generator x⟩⟫_ℂ = 0 := by
  have hlim := (h.tendsto_inv_smul_inner_apply_smul_sub_one x).const_mul I⁻¹
  rw [mul_zero] at hlim
  refine tendsto_nhds_unique ((tendsto_const_nhds (x := Ψ)).inner (𝕜 := ℂ)
    (h.tendsto_smul_apply_smul_sub x)) (hlim.congr fun t => ?_)
  rw [inner_smul_right, inner_sub_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one,
    Complex.real_smul, ofReal_inv, mul_inv, RCLike.ofReal_one, one_pow]
  ring

/-- The **two-point function** of a quasi-free state `Ψ` with covariance `η`, for phase-space
vectors `x` and `y`: `⟨Φ(x) Ψ, Φ(y) Ψ⟩ = (η(x, y) + η(y, x))/4 + iω(x, y)/2`. When `Φ(y) Ψ` lies
in the domain of `Φ(x)`, the left side is the correlation `⟨Ψ, Φ(x) Φ(y) Ψ⟩`, since `Φ(x)` is
symmetric. The real part is the symmetrised
covariance of the two fields, and the imaginary part comes from the commutator
`[Φ(x), Φ(y)] = iω(x, y)`. This is the limit `tendsto_inner_apply_smul_sub_apply_smul_sub`. -/
lemma IsQuasiFree.inner_generator_generator (h : W.IsQuasiFree η Ψ) (x y : V) :
    ⟪W.generator x ⟨Ψ, h.mem_domain_generator x⟩,
      W.generator y ⟨Ψ, h.mem_domain_generator y⟩⟫_ℂ =
      (η x y + η y x : ℂ) / 4 + I * ω x y / 2 := by
  refine tendsto_nhds_unique ((h.tendsto_smul_apply_smul_sub x).inner
    (h.tendsto_smul_apply_smul_sub y)) ((h.tendsto_inner_apply_smul_sub_apply_smul_sub x y).congr
    fun t => ?_)
  rw [inner_smul_left, inner_smul_right, Complex.real_smul, ← mul_assoc]
  congr 1
  simp only [mul_inv, inv_I, mul_neg, map_neg, map_mul, map_inv₀, conj_ofReal, conj_I, ofReal_inv,
    ofReal_pow]
  ring_nf
  rw [I_sq]
  ring

/-- For an antisymmetric form `ω`, the field `Φ(x)` has variance `‖Φ(x) Ψ‖² = η(x, x)/2` in a
quasi-free state `Ψ` with covariance `η`, as its mean is zero. This is the variance of the Gaussian
distribution with characteristic function `⟨Ψ, W(t x) Ψ⟩ = e^{-t² η(x, x)/4}`. -/
lemma IsQuasiFree.norm_generator_sq (h : W.IsQuasiFree η Ψ) (hω : ω.IsAlt) (x : V) :
    ‖W.generator x ⟨Ψ, h.mem_domain_generator x⟩‖ ^ 2 = η x x / 2 := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h.inner_generator_generator, hω.self_eq_zero x]
  simp only [ofReal_zero, mul_zero, zero_div, add_zero, RCLike.re_to_complex, div_ofNat_re, add_re,
    ofReal_re]
  ring

/-!

## F. Wick's rule for Weyl operators

Formally `W(x) = e^{iΦ(x)}`. Wick's rule for a Gaussian state then takes the form
`⟨Ψ, e^{iΦ(x₁)} ⋯ e^{iΦ(xₙ)} Ψ⟩ = exp(-½ Σᵢ ⟨Φ(xᵢ) Ψ, Φ(xᵢ) Ψ⟩ - Σ_{i<j} ⟨Φ(xᵢ) Ψ, Φ(xⱼ) Ψ⟩)`.
Here this is proved with the two-point function `(η(x, y) + η(y, x))/4 + iω(x, y)/2` of
`inner_generator_generator`. Section G proves the usual rule for the moments of the fields.

-/

/-- The two-point correlation of Weyl operators in a quasi-free state `Ψ` with covariance `η`, for
phase-space vectors `x` and `y`. It is the product of the one-point functions `⟨Ψ, W(x) Ψ⟩` and
`⟨Ψ, W(y) Ψ⟩` times the pair factor `e^{-G(x, y)}`. Here `G(x, y) = (η(x, y) + η(y, x))/4 +
iω(x, y)/2` is the two-point function of the fields, `inner_generator_generator`. -/
lemma IsQuasiFree.inner_apply_mul_apply (h : W.IsQuasiFree η Ψ) (x y : V) :
    ⟪Ψ, (W x * W y) Ψ⟫_ℂ = ⟪Ψ, W x Ψ⟫_ℂ * ⟪Ψ, W y Ψ⟫_ℂ *
      cexp (-((η x y + η y x : ℂ) / 4 + I * ω x y / 2)) := by
  rw [apply_mul_apply, smul_apply, inner_smul_right, h, h, h, ← exp_add, ← exp_add, ← exp_add]
  congr 1
  simp only [map_add, LinearMap.add_apply]
  push_cast
  ring

/-- **Wick's rule** for the Weyl operators in a quasi-free state `Ψ` with covariance `η`. For
phase-space vectors `x₁, …, xₙ`, the correlation `⟨Ψ, W(x₁) ⋯ W(xₙ) Ψ⟩` is the product of the
one-point functions `⟨Ψ, W(xᵢ) Ψ⟩` times one pair factor `e^{-G(xᵢ, xⱼ)}` for each pair `i < j`.
Here `G(x, y) = (η(x, y) + η(y, x))/4 + iω(x, y)/2` is the two-point function of the fields. By
`inner_apply_mul_apply`, each pair factor is fixed by the two-point correlation
`⟨Ψ, W(xᵢ) W(xⱼ) Ψ⟩`. So the one- and two-point functions determine all higher correlations. The
proof writes the product as a phase times `W(x₁ + ⋯ + xₙ)`, by `WeylSystem.prod_ofFn_apply`, and
expands the covariance of the sum into pairs, by `LinearMap.BilinForm.apply_sum_sum`. The rule is
named after Wick (1950). Dereziński's Theorem 9.2 states it for the moments of the fields, as sums
over pairings. -/
lemma IsQuasiFree.wick_rule_weyl (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V) :
    ⟪Ψ, (List.ofFn fun i => W (x i)).prod Ψ⟫_ℂ =
      (∏ i, ⟪Ψ, W (x i) Ψ⟫_ℂ) * ∏ i, ∏ j ∈ Finset.Ioi i,
        cexp (-((η (x i) (x j) + η (x j) (x i) : ℂ) / 4 + I * ω (x i) (x j) / 2)) := by
  have hx (i : Fin n) : ⟪Ψ, W (x i) Ψ⟫_ℂ = cexp (-(η (x i) (x i) : ℂ) / 4) := h (x i)
  rw [prod_ofFn_apply, smul_apply, inner_smul_right, h, LinearMap.BilinForm.apply_sum_sum]
  simp only [hx, ← exp_sum, ← exp_add]
  congr 1
  push_cast
  simp only [neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_div,
    ← Finset.mul_sum]
  ring

/-!

## G. Wick's rule for field operators

The products `Φ(x₁) ⋯ Φ(xₙ)` of field operators are all defined on a quasi-free state `Ψ`, since the
Gaussian expectation values `⟨Ψ, W(y) Ψ⟩` are smooth in `y`. Their expectation values are the
moments of the fields. A pairing of the `n` fields is a full `WickContraction n`, which leaves no
field uncontracted. Wick's rule writes each moment as a sum over pairings.

-/

/-- Every product `Φ(x₁) ⋯ Φ(xₙ)` of field operators is defined on a quasi-free state `Ψ`. -/
lemma IsQuasiFree.mem_domain_prod_generator (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V) :
    Ψ ∈ (List.ofFn fun i => W.generator (x i)).prod.domain := by
  refine W.mem_domain_prod_generator_of_contDiff_inner (fun z => ?_) x
  have hη : ContDiff ℝ (⊤ : ℕ∞) fun r : Fin _ → ℝ => η (∑ i, r i • z i) (∑ i, r i • z i) := by
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    fun_prop
  convert ((ofRealCLM.contDiff.comp hη).neg.div_const 4).cexp using 1
  exact funext fun r => h _

/-- In a quasi-free state `Ψ`, the correlation `⟨Ψ, W(y) W(t x) Ψ⟩` of Weyl operators has the
derivative `-⟨Φ(y) Ψ, Φ(x) Ψ⟩ ⟨Ψ, W(y) Ψ⟩` at `t = 0`, for phase-space vectors `x` and `y`. -/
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

/-- The correlation of a Weyl operator `W(y)` with a product of field operators in a quasi-free
state `Ψ`, for phase-space vectors `y` and `x₁, …, xₙ`. It is `⟨Ψ, W(y) Ψ⟩` times a sum over all
Wick contractions of the `n` fields. Each contracted pair `j < k` contributes its two-point function
`⟨Φ(xⱼ) Ψ, Φ(xₖ) Ψ⟩`. Each uncontracted field `Φ(xₖ)` contributes the two-point function
`⟨Φ(y) Ψ, Φ(xₖ) Ψ⟩` times the imaginary unit. -/
lemma IsQuasiFree.inner_apply_prod_generator (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V)
    (y : V) :
    ⟪Ψ, W y ((List.ofFn fun i => W.generator (x i)).prod ⟨Ψ, h.mem_domain_prod_generator x⟩)⟫_ℂ =
      ⟪Ψ, W y Ψ⟫_ℂ * ∑ c : WickContraction n,
        (∏ p, ⟪W.generator (x (c.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
          W.generator (x (c.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ) *
        ∏ i ∈ c.uncontracted, I * ⟪W.generator y ⟨Ψ, h.mem_domain_generator y⟩,
          W.generator (x i) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ := by
  set G : V → V → ℂ := fun x y => ⟪W.generator x ⟨Ψ, h.mem_domain_generator x⟩,
    W.generator y ⟨Ψ, h.mem_domain_generator y⟩⟫_ℂ with hG
  suffices hχ : ∀ χ, (Ψ, χ) ∈ (List.ofFn fun i => W.generator (x i)).prod.graph →
      ⟪Ψ, W y χ⟫_ℂ = ⟪Ψ, W y Ψ⟫_ℂ * ∑ c : WickContraction n,
        (∏ p, G (x (c.fstFieldOfContract p)) (x (c.sndFieldOfContract p))) *
          ∏ i ∈ c.uncontracted, I * G y (x i) from
    hχ _ (LinearPMap.mem_graph _ ⟨Ψ, h.mem_domain_prod_generator x⟩)
  induction n generalizing y with
  | zero =>
    intro χ hχ
    rw [List.ofFn_zero, List.prod_nil] at hχ
    obtain ⟨u, rfl, rfl⟩ := (LinearPMap.mem_graph_iff _).1 hχ
    have : IsEmpty (WickContraction.empty (n := 0)).1 := ⟨fun p => Finset.notMem_empty _ p.2⟩
    rw [WickContraction.sum_WickContraction_nil, Finset.univ_eq_empty, Finset.prod_empty]
    simp
  | succ n ih =>
    intro χ hχ
    rw [List.ofFn_succ, List.prod_cons, LinearPMap.mem_graph_mul_iff] at hχ
    obtain ⟨φ, hφ, hφχ⟩ := hχ
    rw [WickContraction.sum_prod_mul_prod_uncontracted_succ (fun i j => G (x i) (x j))
      (fun i => I * G y (x i))]
    have hmove (t : ℝ) (ψ : H) : ⟪Ψ, W y (W (t • x 0) ψ)⟫_ℂ =
        cexp (-(I * ω y (t • x 0)) / 2) * ⟪Ψ, W (y + t • x 0) ψ⟫_ℂ := by
      rw [← mul_apply_eq_comp, apply_mul_apply, smul_apply, inner_smul_right]
    have hadd (t : ℝ) (z : V) : G (y + t • x 0) z = G y z + t * G (x 0) z := by
      simp only [hG, h.inner_generator_generator, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul]
      push_cast
      ring
    have hfield (z : V) : HasDerivAt (fun t : ℝ => I * (G y z + t * G (x 0) z))
        (I * G (x 0) z) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (G (x 0) z)).const_add
        (G y z)).const_mul I
    have hleft := (((innerSL ℂ Ψ ∘L W y).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0
      (W.hasDerivAt_apply_smul_apply_zero (x 0) hφχ)
    have hright := (h.hasDerivAt_inner_apply_apply_smul (x 0) y).mul
      (HasDerivAt.fun_sum (u := Finset.univ) fun (c : WickContraction n) _ =>
        (HasDerivAt.fun_finsetProd (u := c.uncontracted) fun i _ => hfield (x i.succ)).const_mul
          (∏ p, G (x (c.fstFieldOfContract p).succ) (x (c.sndFieldOfContract p).succ)))
    have hd := hleft.unique (hright.congr_of_eventuallyEq (.of_forall fun t => ?_))
    · refine mul_left_cancel₀ I_ne_zero (Eq.trans (by simp) (hd.trans ?_))
      simp only [ofReal_zero, zero_mul, add_zero, zero_smul, apply_zero, one_apply_eq_self,
        Finset.mul_sum, mul_add, Finset.sum_add_distrib, smul_eq_mul]
      congr 1
      · refine Finset.sum_congr rfl fun c _ => ?_
        linear_combination (-(G y (x 0)) * ⟪Ψ, W y Ψ⟫_ℂ *
          (∏ p, G (x (c.fstFieldOfContract p).succ) (x (c.sndFieldOfContract p).succ)) *
          ∏ i ∈ c.uncontracted, I * G y (x i.succ)) * I_sq
      · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
        ring
    · refine (hmove t φ).trans ?_
      rw [Pi.mul_apply, ih _ _ φ hφ, hmove]
      simp only [hadd, mul_assoc]

/-- **Wick's rule** for the field operators in a quasi-free state `Ψ`. For phase-space vectors
`x₁, …, xₙ`, the moment `⟨Ψ, Φ(x₁) ⋯ Φ(xₙ) Ψ⟩` is a sum over the pairings of the `n` fields. Each
pairing contributes the product of the two-point functions `⟨Φ(xᵢ) Ψ, Φ(xⱼ) Ψ⟩` of its pairs
`i < j`. So the two-point function determines all higher correlations. Dereziński's Theorem 9.2
states this rule together with its converse. -/
lemma IsQuasiFree.wick_rule (h : W.IsQuasiFree η Ψ) {n : ℕ} (x : Fin n → V) :
    ⟪Ψ, (List.ofFn fun i => W.generator (x i)).prod ⟨Ψ, h.mem_domain_prod_generator x⟩⟫_ℂ =
      ∑ c : {c : WickContraction n // c.IsFull},
        ∏ p, ⟪W.generator (x (c.1.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
          W.generator (x (c.1.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ := by
  have hzero := h.inner_apply_prod_generator x 0
  simp only [apply_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K, h.norm_eq_one] at hzero
  rw [hzero, RCLike.ofReal_one, one_pow, one_mul, ← Finset.sum_subtype
    (Finset.univ.filter WickContraction.IsFull) (by simp) fun c : WickContraction n =>
      ∏ p, ⟪W.generator (x (c.fstFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩,
        W.generator (x (c.sndFieldOfContract p)) ⟨Ψ, h.mem_domain_generator _⟩⟫_ℂ,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs with hc
  · rw [show c.uncontracted = ∅ from hc, Finset.prod_empty, mul_one]
  · obtain ⟨i, hi⟩ := Finset.ne_empty_iff_nonempty.1 hc
    rw [Finset.prod_eq_zero hi (by simp [h.inner_generator_generator]), mul_zero]

/-- The moments `⟨Ψ, Φ(x₁) ⋯ Φ(xₙ) Ψ⟩` of an odd number `n` of fields vanish in a quasi-free state
`Ψ`, since an odd number of fields has no pairing. -/
lemma IsQuasiFree.inner_prod_generator_eq_zero_of_odd (h : W.IsQuasiFree η Ψ) {n : ℕ} (hn : Odd n)
    (x : Fin n → V) :
    ⟪Ψ, (List.ofFn fun i => W.generator (x i)).prod ⟨Ψ, h.mem_domain_prod_generator x⟩⟫_ℂ = 0 := by
  have := Fintype.card_eq_zero_iff.1 (WickContraction.card_of_isfull_odd hn)
  rw [h.wick_rule, Finset.univ_eq_empty, Finset.sum_empty]

/-!

## H. Bogoliubov transformations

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
covariance `η(S⁻¹ y, S⁻¹ y)`. Dereziński treats these transformations of the Weyl operators in his
Section 3.4. -/
lemma IsQuasiFree.of_comp (S : V ≃ₗ[ℝ] V) (hS : ∀ x y, ω (S x) (S y) = ω x y)
    (h : (W.comp S.toLinearMap hS).IsQuasiFree η Ψ) :
    W.IsQuasiFree (η.compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) Ψ :=
  fun y => by simpa using h (S.symm y)

/-!

## I. The covariance fixes the representation

-/

variable? {H' : Type*} [QuantumHilbertSpace H'] =>
  {H' : Type*} [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']

/-- **Uniqueness of quasi-free representations.** Let `Ψ` be a cyclic quasi-free state of the Weyl
system `W`, and `Ψ'` a cyclic quasi-free state of a second Weyl system `W'` for the same form. If
their covariances agree, `η(y, y) = η'(y, y)` for every phase-space vector `y`, then a unitary
operator `U` maps `Ψ` to `Ψ'` and turns each `W(x)` into `W'(x)`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv {W' : WeylSystem ω (H' →L[ℂ] H')}
    {η' : LinearMap.BilinForm ℝ V} {Ψ' : H'} (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) (h' : W'.IsQuasiFree η' Ψ')
    (hΨ' : DenseRange (Finsupp.linearCombination ℂ fun y => W' y Ψ')) (hη : ∀ y, η y y = η' y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H', U Ψ = Ψ' ∧ ∀ x ψ, U (W x ψ) = W' x (U ψ) :=
  exists_linearIsometryEquiv_of_inner_apply_eq hΨ hΨ' fun y => by rw [h, h', hη]

/-- Two Weyl systems with cyclic quasi-free states of the same covariance are unitarily equivalent.
So the covariance of a cyclic quasi-free state fixes the whole representation. -/
lemma IsQuasiFree.isUnitarilyEquivalent {W' : WeylSystem ω (H' →L[ℂ] H')}
    {η' : LinearMap.BilinForm ℝ V} {Ψ' : H'} (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) (h' : W'.IsQuasiFree η' Ψ')
    (hΨ' : DenseRange (Finsupp.linearCombination ℂ fun y => W' y Ψ')) (hη : ∀ y, η y y = η' y y) :
    W.IsUnitarilyEquivalent W' :=
  let ⟨U, _, hU⟩ := h.exists_linearIsometryEquiv hΨ h' hΨ' hη
  ⟨U, hU⟩

/-- A Bogoliubov transformation between two quasi-free states is carried out by a unitary operator.
Let `S` be an invertible linear map of phase space that preserves the symplectic form. Let `Ψ` and
`Ψ'` be cyclic quasi-free states of `W` with covariances `η` and `η'`, related by
`η'(S y, S y) = η(y, y)`. Then a unitary operator `U` maps `Ψ` to `Ψ'`, with `U W(x) = W(S x) U`
for every phase-space vector `x`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv_apply_comp {η' : LinearMap.BilinForm ℝ V} {Ψ' : H}
    (S : V ≃ₗ[ℝ] V) (hS : ∀ x y, ω (S x) (S y) = ω x y) (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ)) (h' : W.IsQuasiFree η' Ψ')
    (hΨ' : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ'))
    (hη : ∀ y, η' (S y) (S y) = η y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H, U Ψ = Ψ' ∧ ∀ x ψ, U (W x ψ) = W (S x) (U ψ) := by
  have hd : DenseRange (Finsupp.linearCombination ℂ fun y => W.comp S.toLinearMap hS y Ψ') := by
    rw [DenseRange, ← LinearMap.coe_range, Finsupp.range_linearCombination] at hΨ' ⊢
    convert hΨ' using 3
    exact S.surjective.range_comp fun y => W y Ψ'
  exact h.exists_linearIsometryEquiv hΨ (h'.comp S.toLinearMap hS) hd fun y => by simp [hη]

/-- A Bogoliubov transformation `S` that keeps the covariance of a cyclic quasi-free state `Ψ` is
carried out by a unitary operator `U` that leaves `Ψ` unchanged. Here the covariance is kept if
`η(S y, S y) = η(y, y)` for every phase-space vector `y`. Then `U Ψ = Ψ` and `U W(x) = W(S x) U`
for every phase-space vector `x`. For the vacuum of `n` harmonic oscillators these are the
transformations that keep `‖q‖² + ‖p‖²`, such as the time evolution. -/
lemma IsQuasiFree.exists_linearIsometryEquiv_apply_eq_self (S : V ≃ₗ[ℝ] V)
    (hS : ∀ x y, ω (S x) (S y) = ω x y) (h : W.IsQuasiFree η Ψ)
    (hΨ : DenseRange (Finsupp.linearCombination ℂ fun y => W y Ψ))
    (hη : ∀ y, η (S y) (S y) = η y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H, U Ψ = Ψ ∧ ∀ x ψ, U (W x ψ) = W (S x) (U ψ) :=
  h.exists_linearIsometryEquiv_apply_comp S hS hΨ h hΨ hη

/-- In an irreducible Weyl system, a Bogoliubov transformation `S` between two quasi-free states `Ψ`
and `Ψ'` is carried out by a unitary operator. If their covariances are related by
`η'(S y, S y) = η(y, y)`, a unitary `U` maps `Ψ` to `Ψ'`, with `U W(x) = W(S x) U` for every
phase-space vector `x`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv_apply_comp_of_isIrreducible
    {η' : LinearMap.BilinForm ℝ V} {Ψ' : H} (hW : W.IsIrreducible) (S : V ≃ₗ[ℝ] V)
    (hS : ∀ x y, ω (S x) (S y) = ω x y) (h : W.IsQuasiFree η Ψ) (h' : W.IsQuasiFree η' Ψ')
    (hη : ∀ y, η' (S y) (S y) = η y y) :
    ∃ U : H ≃ₗᵢ[ℂ] H, U Ψ = Ψ' ∧ ∀ x ψ, U (W x ψ) = W (S x) (U ψ) :=
  h.exists_linearIsometryEquiv_apply_comp S hS (hW.denseRange_linearCombination h.ne_zero) h'
    (hW.denseRange_linearCombination h'.ne_zero) hη

/-!

## J. Examples: the vacuum and squeezed vacua

-/

/-- Every regular Weyl system of the phase space `ℝⁿ × ℝⁿ`, on a nonzero Hilbert space, has a
quasi-free vacuum: a state `Ω` with the vacuum covariance `Space.vacuumCovariance`, so
`⟨Ω, W(q, p) Ω⟩ = e^{-(‖q‖² + ‖p‖²)/4}`. This is the state in which every oscillator is in its
ground state, found by `WeylSystem.exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm`. -/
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
vacuum covariance after `S`. For `S⁻¹ y = (q', p')` this covariance is `‖q'‖² + ‖p'‖²`. For one
oscillator and `S(q, p) = (e^r q, e^{-r} p)` with a real `r`, the covariance is
`e^{-2r} q² + e^{2r} p²`. For `r > 0` the fluctuations of the position are squeezed below those
of the vacuum, at the cost of larger fluctuations of the momentum. The state is the vacuum of the
transformed Weyl system `y ↦ W(S y)`. -/
lemma exists_isQuasiFree_vacuumCovariance_compl₁₂ {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} [Nontrivial H] (hW : W.IsRegular)
    (S : (Space n × Space n) ≃ₗ[ℝ] (Space n × Space n))
    (hS : ∀ x y, Space.symplecticForm n (S x) (S y) = Space.symplecticForm n x y) :
    ∃ Ψ : H, W.IsQuasiFree
      ((Space.vacuumCovariance n).compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) Ψ := by
  obtain ⟨Ψ, h⟩ := exists_isQuasiFree_vacuumCovariance (hW.comp S.toLinearMap hS)
  exact ⟨Ψ, h.of_comp S hS⟩

/-- The **squeeze operator**. Let `W` be an irreducible Weyl system of the phase space `ℝⁿ × ℝⁿ`
with a quasi-free vacuum `Ω`, and let `S` be a Bogoliubov transformation. Then a unitary operator
`U` turns each `W(x)` into `W(S x)`, `U W(x) = W(S x) U`. It maps the vacuum to the squeezed vacuum
`U Ω`, which is quasi-free with the vacuum covariance after `S`. For `S⁻¹ y = (q', p')` this
covariance is `‖q'‖² + ‖p'‖²`. -/
lemma IsQuasiFree.exists_linearIsometryEquiv_isQuasiFree_vacuumCovariance_compl₁₂ {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} {Ω : H}
    (h : W.IsQuasiFree (Space.vacuumCovariance n) Ω) (hW : W.IsIrreducible)
    (S : (Space n × Space n) ≃ₗ[ℝ] (Space n × Space n))
    (hS : ∀ x y, Space.symplecticForm n (S x) (S y) = Space.symplecticForm n x y) :
    ∃ U : H ≃ₗᵢ[ℂ] H, W.IsQuasiFree
      ((Space.vacuumCovariance n).compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) (U Ω) ∧
      ∀ x ψ, U (W x ψ) = W (S x) (U ψ) := by
  have := hW.nontrivial
  obtain ⟨Ψ, hΨ⟩ := exists_isQuasiFree_vacuumCovariance_compl₁₂
    (h.isRegular_of_isIrreducible (Space.symplecticForm_isAlt n) hW) S hS
  obtain ⟨U, hU, hUW⟩ := h.exists_linearIsometryEquiv_apply_comp_of_isIrreducible hW S hS hΨ
    fun y => by simp
  exact ⟨U, hU ▸ hΨ, hUW⟩

end WeylSystem

end QuantumMechanics
