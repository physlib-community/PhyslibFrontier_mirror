/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Basic
public import PhyslibFrontier.SpaceAndTime.Space.VacuumCovariance
/-!

# The vacuum and squeezed vacua as quasi-free states

## i. Overview

The phase space of `n` harmonic oscillators is `ℝⁿ × ℝⁿ`. Its vectors are the pairs `(q, p)` with
`q` and `p` in `ℝⁿ`. The vacuum of the oscillators is the state in which every oscillator is in its
ground state. It is quasi-free with the vacuum covariance
`η((q, p), (q', p')) = q·q' + p·p'` of `Space.vacuumCovariance`.

A Bogoliubov transformation `S` is an invertible linear map of phase space that preserves the
symplectic form. Applied to the vacuum it gives a squeezed vacuum, a quasi-free state with
covariance `η(S⁻¹ y, S⁻¹ y)` at the phase-space vector `y`. For one oscillator and
`S(q, p) = (e^r q, e^{-r} p)`, with a real number `r`, this covariance is `e^{-2r} q² + e^{2r} p²`.
For `r > 0` the fluctuations of the position are squeezed below those of the vacuum. Those of the
momentum are larger.

In an irreducible Weyl system `W` the squeeze operator maps the vacuum to a squeezed vacuum. It is a
unitary operator `U` with `U W(x) = W(S x) U` for every phase-space vector `x`.

## ii. Key results

- `WeylSystem.exists_isQuasiFree_vacuumCovariance` : every regular Weyl system of `ℝⁿ × ℝⁿ` has a
  quasi-free vacuum.
- `WeylSystem.exists_isQuasiFree_vacuumCovariance_compl₁₂` : it also has a squeezed vacuum for
  every Bogoliubov transformation.
- `WeylSystem.IsQuasiFree.exists_linearIsometryEquiv_isQuasiFree_vacuumCovariance_compl₁₂` : the
  squeeze operator maps the vacuum to a squeezed vacuum.

## iii. Table of contents

- A. The vacuum
- B. Squeezed vacua

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.1 (bosonic quasi-free vectors),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS1. [ref: derezinski2006]
* Wikipedia contributors, Squeeze operator (a unitary operator that maps the vacuum to a squeezed
  vacuum). <https://en.wikipedia.org/wiki/Squeeze_operator>. [ref: wikipedia_squeeze_operator]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-!

## A. The vacuum

-/

/-- Every regular Weyl system of the phase space `ℝⁿ × ℝⁿ`, on a nonzero Hilbert space, has a
vacuum `Ω`, a quasi-free state with the covariance `Space.vacuumCovariance`. -/
lemma exists_isQuasiFree_vacuumCovariance {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} [Nontrivial H] (hW : W.IsRegular) :
    ∃ Ω : H, W.IsQuasiFree (Space.vacuumCovariance n) Ω := by
  obtain ⟨Ω, -, h⟩ := exists_inner_apply_eq_exp_neg_sq_norm_add_sq_norm hW
  refine ⟨Ω, fun x => ?_⟩
  rw [h, Space.vacuumCovariance_apply_self]
  push_cast
  rfl

/-!

## B. Squeezed vacua

-/

/-- Every regular Weyl system of the phase space `ℝⁿ × ℝⁿ`, on a nonzero Hilbert space, has a
squeezed vacuum for every Bogoliubov transformation `S`. This is a quasi-free state whose
covariance at a phase-space vector `y` is the vacuum covariance at `S⁻¹ y`. -/
lemma exists_isQuasiFree_vacuumCovariance_compl₁₂ {n : ℕ}
    {W : WeylSystem (Space.symplecticForm n) (H →L[ℂ] H)} [Nontrivial H] (hW : W.IsRegular)
    (S : (Space n × Space n) ≃ₗ[ℝ] (Space n × Space n))
    (hS : ∀ x y, Space.symplecticForm n (S x) (S y) = Space.symplecticForm n x y) :
    ∃ Ψ : H, W.IsQuasiFree
      ((Space.vacuumCovariance n).compl₁₂ S.symm.toLinearMap S.symm.toLinearMap) Ψ := by
  obtain ⟨Ψ, h⟩ := exists_isQuasiFree_vacuumCovariance (hW.comp S.toLinearMap hS)
  exact ⟨Ψ, h.of_comp S hS⟩

/-- The **squeeze operator** of a Bogoliubov transformation `S`, in an irreducible Weyl system `W`
of the phase space `ℝⁿ × ℝⁿ` with vacuum `Ω`. It is a unitary operator `U` with
`U W(x) = W(S x) U` for the Weyl operators `W(x)` of all phase-space vectors `x`, and it maps `Ω` to
a squeezed vacuum. -/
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
