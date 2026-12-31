/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.Operators.WeylOperator.MatrixElements
public import PhyslibFrontier.QuantumMechanics.Operators.WeylOperator.Schwartz
public import PhyslibFrontier.QuantumMechanics.WeylSystem.Generator
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsUnitarilyEquivalent
public import PhyslibFrontier.QuantumMechanics.WeylSystem.WeylAlgebra.Basic
/-!

# The Schrödinger representation of the Weyl relations

## i. Overview

For a particle in `n` dimensions the phase space is `ℝ²ⁿ = ℝⁿ × ℝⁿ`, with the symplectic form
`Π((q, p), (q', p')) = q·p' - p·q'` of `Space.symplecticForm`. The Schrödinger representation of
the Weyl relations assigns to each phase-space vector `(q, p)` the Weyl operator
`(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)` on `L²(ℝⁿ)`, the operator `weylOperator`. Here we
package these operators as a `WeylSystem`, using the Weyl relations proved for `weylOperator`.
This is the Hilbert space representation of the Weyl relations for a particle in `n` dimensions.

This Weyl system is regular: `W_S(t x) ψ` depends continuously on `t`, so field operators
exist as generators of the groups `t ↦ W_S(t x)`. These generators are the expected ones: the
generator along `x = (q, p)` is the closure `A̅_S(x)` of `A_S(q, p) = q·Q + p·P` on the Schwartz
functions. This is how we express `W_S(t x) = e^{it A̅_S(x)}`, as the exponential of an unbounded
operator is not defined in Physlib.

The representation is also irreducible: no proper nonzero closed subspace of `L²(ℝⁿ)` is mapped into
itself by all Weyl operators. So `L²(ℝⁿ)` describes a single spinless particle. It has no internal
degrees of freedom, such as spin.

It is also a representation of the abstract Weyl algebra of `ℝ²ⁿ`, and it is faithful: the
abstract algebra and the concrete operators on `L²(ℝⁿ)` have the same norms.

Finally, the Stone–von Neumann theorem says that for finitely many degrees of freedom this is the
only regular irreducible Weyl system, up to a unitary change of description. So Heisenberg's
matrices and Schrödinger's wavefunctions describe the same quantum mechanics. The phase space is
`ℝⁿ × ℝⁿ` after a choice of canonical coordinates, `Space.exists_linearEquiv_symplecticForm_eq`.
There, any two regular irreducible Weyl systems are unitarily equivalent,
`WeylSystem.IsIrreducible.isUnitarilyEquivalent`. The theorem fails for infinitely many degrees of
freedom, as in quantum field theory, and this is why the phase space must be finite-dimensional.

## ii. Key results

- `WeylSystem.schrodingerRepresentation` : the Weyl system `x ↦ W_S(x)` on `L²(ℝⁿ)`.
- `WeylSystem.weylOperator_smul_eq_unitaryExponential` : the exponential of the closed
  Schrödinger field operator.
- `WeylSystem.schrodingerRepresentation_isRegular` : the Schrödinger representation is regular.
- `WeylSystem.schrodingerRepresentationFieldOperator_le_generator` : on Schwartz functions, the
  generator of `t ↦ W_S(t x)` is `A_S(x)`.
- `WeylSystem.generator_schrodingerRepresentation` : the generator of `t ↦ W_S(t x)` is `A̅_S(x)`.
- `WeylSystem.schrodingerRepresentation_isIrreducible` : the Schrödinger representation is
  irreducible.
- `WeylSystem.exists_isometry_schrodingerRepresentation` : the Schrödinger representation is a
  faithful representation of the Weyl algebra.
- `WeylSystem.stone_von_neumann` : the Stone–von Neumann theorem.

## iii. Table of contents

- A. The Schrödinger representation
- B. Regularity
- C. The field operators generate the Weyl operators
- D. Irreducibility
- E. The representation of the Weyl algebra
- F. The Stone–von Neumann theorem

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation),
  https://arxiv.org/pdf/math-ph/0511030#page=11. [ref: derezinski2006]
* B. C. Hall, Quantum Theory for Mathematicians, Chapter 14, and Theorem 14.8 (the Stone–von Neumann
  theorem). [ref: hall2013quantum]
* M. H. Stone, Linear Transformations in Hilbert Space III. Operational Methods and Group Theory,
  Proc. Natl. Acad. Sci. 16 (1930), 172–175, theorem on p. 174 (announcement of the Stone–von
  Neumann theorem).
  <https://archive.org/details/sim_proceedings-of-the-national-academy-of-sciences-usa_1930-02-15_16_2/page/174>.
  [ref: stone_1930]
* J. von Neumann, Die Eindeutigkeit der Schrödingerschen Operatoren, Math. Ann. 104 (1931),
  570–578, Section 1, p. 572 (the theorem),
  <https://gdz.sub.uni-goettingen.de/id/PPN235181684_0104?tify=%7B%22pages%22%3A%5B576%5D%7D>,
  and Section 3, from p. 575 (its proof),
  <https://gdz.sub.uni-goettingen.de/id/PPN235181684_0104?tify=%7B%22pages%22%3A%5B579%5D%7D>.
  [ref: vonneumann_1931]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

/-!

## A. The Schrödinger representation

-/

/-- The Schrödinger representation of the Weyl relations: the Weyl system on `L²(ℝⁿ)` for the
standard symplectic form, whose Weyl operator at the phase-space vector `(q, p)` is
`(W_S(q, p) ψ)(r) = e^{iq·(r + p/2)} ψ(r + p)`. -/
noncomputable def schrodingerRepresentation (n : ℕ) :
    WeylSystem (Space.symplecticForm n) (SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n) where
  toFun := weylOperator
  apply_zero' := weylOperator_zero
  star_apply' := star_weylOperator
  apply_mul_apply' := weylOperator_mul_weylOperator

@[simp]
lemma schrodingerRepresentation_apply {n : ℕ} (x : Space n × Space n) :
    schrodingerRepresentation n x = weylOperator x := rfl

/-!

## B. Regularity

-/

open Complex in
/-- The Schrödinger representation is regular: `W_S(t x) ψ` depends continuously on `t` for every
phase-space vector `x = (q, p)` and every state `ψ`. By the Weyl relations
`W_S(t x) = e^{iΠ((0, t p), (t q, 0))/2} W_S(0, t p) W_S(t q, 0)`, a continuous phase times a
shift by `t p` after a plane wave `e^{itq·r}`. The plane wave has continuous matrix elements, so it
is strongly continuous because it is unitary, and shifts are continuous in `L²(ℝⁿ)`. -/
lemma schrodingerRepresentation_isRegular (n : ℕ) : (schrodingerRepresentation n).IsRegular := by
  intro x ψ
  have hwave : Continuous fun t : ℝ => weylOperator (t • x.1, (0 : Space n)) ψ := by
    simpa using (schrodingerRepresentation n).continuous_apply_smul_apply_of_continuous_inner
      (Space.symplecticForm_isAlt n) (x.1, 0) ψ
      (fun φ => by simpa using continuous_inner_weylOperator_smul_zero x.1 φ ψ)
  refine ((Continuous.cexp (by simp only [Space.symplecticForm_apply]; fun_prop :
    Continuous fun t : ℝ =>
      I * Space.symplecticForm n ((0 : Space n), t • x.2) (t • x.1, 0) / 2)).smul
    (continuous_weylOperator_zero_smul_apply x.2 hwave)).congr fun t => ?_
  rw [Pi.smul_apply', ← mul_apply_eq_comp, weylOperator_mul_weylOperator, _root_.smul_apply,
    smul_smul, ← exp_add, neg_div, add_neg_cancel, exp_zero, one_smul, Prod.mk_add_mk, zero_add,
    add_zero]
  rfl

/-!

## C. The field operators generate the Weyl operators

-/

open MeasureTheory SpaceDHilbertSpace in
/-- For every phase-space vector `x = (q, p)`, the generator of the Weyl operators `t ↦ W_S(t x)`
of the Schrödinger representation acts on Schwartz functions as the field operator
`A_S(x) = q·Q + p·P`. -/
lemma schrodingerRepresentationFieldOperator_le_generator {n : ℕ} (x : Space n × Space n) :
    schrodingerRepresentationFieldOperator x ≤ (schrodingerRepresentation n).generator x := by
  refine LinearPMap.le_of_le_graph fun u hu => ?_
  obtain ⟨ψ, hψ, hφ⟩ := (LinearPMap.mem_graph_iff _).1 hu
  obtain ⟨f, rfl⟩ := (schwartzEquiv volume).surjective ψ
  rw [schrodingerRepresentationFieldOperator_apply, LinearEquiv.symm_apply_apply] at hφ
  rw [← Prod.mk.eta (p := u), ← hψ, ← hφ]
  refine mem_graph_generator_of_hasDerivAt_inner _ x (schrodingerRepresentation_isRegular n)
    (SchwartzSubmodule.dense n volume) fun φ hφ t => ?_
  obtain ⟨g, hg⟩ := (schwartzEquiv volume).surjective ⟨φ, hφ⟩
  obtain rfl : (schwartzEquiv volume g : SpaceDHilbertSpace n) = φ := congrArg Subtype.val hg
  exact hasDerivAt_inner_weylOperator_smul x f g t

/-- In the Schrödinger representation, for every phase-space vector `x = (q, p)`, the generator of
the Weyl operators `t ↦ W_S(t x)` is the closure `A̅_S(x)` of the field operator
`A_S(x) = q·Q + p·P` on Schwartz functions. This is the meaning of `W_S(t x) = e^{it A̅_S(x)}`. It
holds because `A_S(x)` agrees with the generator on the Schwartz functions, which are dense and
mapped into themselves by every `W_S(t x)`. By Stone's theorem, `isSelfAdjoint_generator`, the
closure `A̅_S(x)` is therefore self-adjoint. -/
lemma generator_schrodingerRepresentation {n : ℕ} (x : Space n × Space n) :
    (schrodingerRepresentation n).generator x =
      (schrodingerRepresentationFieldOperator x).closure :=
  (closure_eq_generator_of_le _ x (Space.symplecticForm_isAlt n)
    (schrodingerRepresentation_isRegular n)
    (schrodingerRepresentationFieldOperator_hasDenseDomain x)
    (schrodingerRepresentationFieldOperator_le_generator x)
    fun s _ hψ => weylOperator_mem_schwartzSubmodule (s • x) hψ).symm

/-- The closure of the Schrödinger field for a phase-space vector `x` on Schwartz functions
generates the one-parameter group of Weyl displacements by real multiples of `x`. -/
lemma isUnitaryExponential_schrodingerRepresentationFieldOperator_closure {n : ℕ}
    (x : Space n × Space n) :
    (schrodingerRepresentationFieldOperator x).closure.IsUnitaryExponential
      (fun t : ℝ => weylOperator (t • x)) := by
  rw [← generator_schrodingerRepresentation]
  exact (schrodingerRepresentation n).isUnitaryExponential_generator x
    (Space.symplecticForm_isAlt n) (schrodingerRepresentation_isRegular n)

/-- In the Schrödinger representation, the Weyl displacement by `t • x` is the unitary
exponential at parameter `t` of the closed field operator for the phase-space vector `x`. -/
lemma weylOperator_smul_eq_unitaryExponential {n : ℕ} (x : Space n × Space n) (t : ℝ) :
    weylOperator (t • x) = (schrodingerRepresentationFieldOperator x).closure.unitaryExponential
      ⟨_, isUnitaryExponential_schrodingerRepresentationFieldOperator_closure x⟩ t :=
  congrFun (LinearPMap.IsUnitaryExponential.eq_unitaryExponential
    (isUnitaryExponential_schrodingerRepresentationFieldOperator_closure x) _) t

/-!

## D. Irreducibility

-/

open MeasureTheory in
/-- The Schrödinger representation is irreducible: the only closed subspaces of `L²(ℝⁿ)` that every
`W_S(q, p)` maps into themselves are `0` and `L²(ℝⁿ)`. For any two nonzero states `φ` and `ψ`
some matrix element `⟨φ, W_S(q, p) ψ⟩` is nonzero, by
`eq_zero_or_eq_zero_of_inner_weylOperator_eq_zero`. The Hilbert space is nonzero because it
contains the wavefunction equal to `1` on the unit ball and `0` outside. This includes
`n = 0`, where the Hilbert space is one-dimensional. -/
lemma schrodingerRepresentation_isIrreducible (n : ℕ) :
    (schrodingerRepresentation n).IsIrreducible := by
  refine (isIrreducible_iff_inner_apply_eq_zero _).2 ⟨?_, fun ψ φ h =>
    (eq_zero_or_eq_zero_of_inner_weylOperator_eq_zero h).symm⟩
  have hball := (Metric.measure_ball_pos volume (0 : Space n) one_pos).ne'
  refine ⟨indicatorConstLp 2 (measurableSet_ball (x := (0 : Space n)) (ε := 1))
    measure_ball_lt_top.ne (1 : ℂ), 0, fun h => ?_⟩
  have hnorm := congrArg norm h
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top] at hnorm
  simp [Measure.real, ENNReal.toReal_eq_zero_iff, hball, measure_ball_lt_top.ne] at hnorm

/-!

## E. The representation of the Weyl algebra

-/

/-- The Schrödinger representation is a faithful representation of the Weyl algebra of `ℝ²ⁿ`: there
is a *-homomorphism from the Weyl algebra to the bounded operators on `L²(ℝⁿ)` that maps the
abstract Weyl operator of each phase-space vector `x` to the Schrödinger Weyl operator `W_S(x)` and
preserves norms. It is unique by `WeylAlgebra.existsUnique_starAlgHom`. -/
lemma exists_isometry_schrodingerRepresentation (n : ℕ) :
    ∃ π : WeylAlgebra (Space.symplecticForm_isAlt n) →⋆ₐ[ℂ]
        (SpaceDHilbertSpace n →L[ℂ] SpaceDHilbertSpace n),
      (∀ x, π (WeylAlgebra.weylSystem _ x) = weylOperator x) ∧ Isometry π := by
  have := (schrodingerRepresentation_isIrreducible n).nontrivial
  obtain ⟨π, hπ, -⟩ := WeylAlgebra.existsUnique_starAlgHom (Space.symplecticForm_isAlt n)
    (Space.symplecticForm_nondegenerate n) (schrodingerRepresentation n)
  exact ⟨π, hπ, (WeylAlgebra.isCCRAlgebra_weylSystem _).isometry (Space.symplecticForm_isAlt n)
    (Space.symplecticForm_nondegenerate n) π⟩

/-!

## F. The Stone–von Neumann theorem

-/

/-- The Stone–von Neumann theorem. Let `W` be a regular irreducible Weyl system, on a Hilbert space
`H`, of a finite-dimensional phase space `V` with symplectic form `ω`. Then there are canonical
coordinates `φ : V → ℝⁿ × ℝⁿ`, for some `n`. They turn `ω` into the standard symplectic form
`Π((q, p), (q', p')) = q·p' - p·q'` of `Space.symplecticForm`, that is, `Π(φ(x), φ(y)) = ω(x, y)`
for all phase-space vectors `x` and `y`. There is also a unitary operator `U : H → L²(ℝⁿ)` with
`U W(x) ψ = W_S(φ(x)) U ψ` for every phase-space vector `x` and every state `ψ`. Here `W_S` is the
Schrödinger representation, `schrodingerRepresentation`. So `W` is the Schrödinger representation
in another description. Stone announced the theorem in 1930 and von Neumann proved it in 1931. It
is in Chapter 14 of Hall. -/
lemma stone_von_neumann {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    {ω : LinearMap.BilinForm ℝ V} (hω : ω.IsAlt) (hnd : ω.Nondegenerate)
    {W : WeylSystem ω (H →L[ℂ] H)} (hreg : W.IsRegular) (hW : W.IsIrreducible) :
    ∃ (n : ℕ) (φ : V ≃ₗ[ℝ] Space n × Space n) (U : H ≃ₗᵢ[ℂ] SpaceDHilbertSpace n),
      (∀ x y, Space.symplecticForm n (φ x) (φ y) = ω x y) ∧
      ∀ x ψ, U (W x ψ) = schrodingerRepresentation n (φ x) (U ψ) := by
  obtain ⟨n, φ, hφ⟩ := Space.exists_linearEquiv_symplecticForm_eq hω hnd
  have hφ' (x y) : ω (φ.symm.toLinearMap x) (φ.symm.toLinearMap y) =
      Space.symplecticForm n x y := by
    simp [← hφ]
  obtain ⟨U, hU⟩ := (hW.comp φ.symm.toLinearMap hφ' φ.symm.surjective).isUnitarilyEquivalent
    (schrodingerRepresentation_isIrreducible n) (hreg.comp _ hφ')
    (schrodingerRepresentation_isRegular n)
  exact ⟨n, φ, U, hφ, fun x ψ => by simpa using hU (φ x) ψ⟩

end WeylSystem

end QuantumMechanics
