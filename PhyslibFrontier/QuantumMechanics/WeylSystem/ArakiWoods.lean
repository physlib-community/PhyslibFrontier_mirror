/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Generator
public import PhyslibFrontier.QuantumMechanics.WeylSystem.IsQuasiFree.Vacuum
public import PhyslibFrontier.QuantumMechanics.WeylSystem.SchrodingerRepresentation.Basic
public import PhyslibFrontier.SpaceAndTime.Space.ArakiWoodsMap
public import PhyslibFrontier.SpaceAndTime.Space.OccupationCovariance
/-!

# The Araki–Woods representation

## i. Overview

In a gas of bosons at positive density, or in oscillators at positive temperature, every mode `i`
holds a mean number `ρ_i` of quanta. Such a state is usually described by a density matrix. Araki
and Woods found a description by a state vector. The price is that the number of modes doubles.

Take `n` oscillators together with `n` further oscillators, their mirror modes. A Weyl system `W`
of all `2n` oscillators has phase-space vectors in `ℝⁿ⁺ⁿ × ℝⁿ⁺ⁿ`. The map `Space.arakiWoodsMap`
sends phase-space vectors of the first `n` oscillators into this space. The left Araki–Woods
representation assigns to the phase-space vector `(q, p)` of the first `n` oscillators the operator
`W((√(1 + ρ) q, √ρ q), (√(1 + ρ) p, -√ρ p))`.
Here `√(1 + ρ) q` has the components `√(1 + ρ_i) q_i`, and the others are formed in the same way.
The sign of the mirror momentum makes the symplectic form of the mirror modes count negatively. The
total is `(1 + ρ_i) - ρ_i = 1` for each mode, so these operators again satisfy the Weyl relations of
`n` oscillators.

In this representation the vacuum of the `2n` oscillators is a quasi-free state of the `n`
oscillators. Its covariance is `Space.occupationCovariance ρ`, and oscillator `i` holds `ρ_i` quanta
on average.

Exchanging the factors `√(1 + ρ)` and `√ρ` gives the right Araki–Woods representation. Its operators
commute with all operators of the left one. They satisfy the Weyl relations with the opposite sign
of the symplectic form.

Araki and Woods treat infinitely many modes, for the infinite Bose gas. Here the number of modes is
finite.

## ii. Key results

- `WeylSystem.leftArakiWoods`, `WeylSystem.rightArakiWoods` : the left and right Araki–Woods
  representations.
- `WeylSystem.commute_leftArakiWoods_rightArakiWoods` : the two representations commute.
- `WeylSystem.IsQuasiFree.leftArakiWoods` : the vacuum of the doubled system is quasi-free, with the
  covariance for the mean occupation numbers `ρ`.
- `WeylSystem.IsQuasiFree.norm_generator_leftArakiWoods_sq_add` : the mean energy of oscillator
  `i` is `ρ_i + 1/2`.
- `WeylSystem.exists_isQuasiFree_leftArakiWoods_schrodingerRepresentation` : a state with any given
  mean occupation numbers exists as a wavefunction of `2n` coordinates.

## iii. Table of contents

- A. The left and right representations
- B. The vacuum of the doubled system
- C. Mean occupation numbers
- D. Realisation by wavefunctions

## iv. References

* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3 (the left and right representations of Araki and Woods),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.SS3. [ref: derezinski2006]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 9.3, Theorem 9.4, parts (1), (2) and (4) (the two representations are regular,
  and the vacuum is quasi-free),
  https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S9.Thmtheorem4. [ref: derezinski2006]

-/

@[expose] public section

namespace QuantumMechanics

namespace WeylSystem

open scoped InnerProductSpace NNReal

variable {n : ℕ}

/-!

## A. The left and right representations

-/

section

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A]

/-- The left Araki–Woods representation of `n` oscillators with mean occupation numbers `ρ`, built
from a Weyl system `W` of `2n` oscillators. The Weyl operator of `(q, p)` is
`W((√(1 + ρ) q, √ρ q), (√(1 + ρ) p, -√ρ p))`. -/
noncomputable def leftArakiWoods (W : WeylSystem (Space.symplecticForm (n + n)) A)
    (ρ : Fin n → ℝ≥0) : WeylSystem (Space.symplecticForm n) A :=
  W.comp (Space.arakiWoodsMap (fun i => √(1 + ρ i)) fun i => √(ρ i)) fun x y => by
    rw [Space.symplecticForm_arakiWoodsMap, Space.symplecticForm_apply, Space.inner_eq_sum,
      Space.inner_eq_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    ring

/-- The right Araki–Woods representation of `n` oscillators with mean occupation numbers `ρ`, built
from a Weyl system `W` of `2n` oscillators. The Weyl operator of `(q, p)` is
`W((√ρ q, √(1 + ρ) q), (√ρ p, -√(1 + ρ) p))`. The symplectic form has the opposite sign. -/
noncomputable def rightArakiWoods (W : WeylSystem (Space.symplecticForm (n + n)) A)
    (ρ : Fin n → ℝ≥0) : WeylSystem (-Space.symplecticForm n) A :=
  W.comp (Space.arakiWoodsMap (fun i => √(ρ i)) fun i => √(1 + ρ i)) fun x y => by
    rw [Space.symplecticForm_arakiWoodsMap, LinearMap.neg_apply, LinearMap.neg_apply,
      Space.symplecticForm_apply, Space.inner_eq_sum, Space.inner_eq_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]
    ring

lemma leftArakiWoods_apply (W : WeylSystem (Space.symplecticForm (n + n)) A) (ρ : Fin n → ℝ≥0)
    (x : Space n × Space n) :
    W.leftArakiWoods ρ x = W (Space.arakiWoodsMap (fun i => √(1 + ρ i)) (fun i => √(ρ i)) x) := rfl

lemma rightArakiWoods_apply (W : WeylSystem (Space.symplecticForm (n + n)) A) (ρ : Fin n → ℝ≥0)
    (x : Space n × Space n) :
    W.rightArakiWoods ρ x = W (Space.arakiWoodsMap (fun i => √(ρ i)) (fun i => √(1 + ρ i)) x) := rfl

/-- Every operator of the left Araki–Woods representation commutes with every operator of the right
one. -/
lemma commute_leftArakiWoods_rightArakiWoods (W : WeylSystem (Space.symplecticForm (n + n)) A)
    (ρ : Fin n → ℝ≥0) (x y : Space n × Space n) :
    Commute (W.leftArakiWoods ρ x) (W.rightArakiWoods ρ y) := by
  refine W.commute_apply_of_apply_eq_zero (Space.symplecticForm_isAlt _) ?_
  rw [Space.symplecticForm_arakiWoodsMap]
  exact Finset.sum_eq_zero fun i _ => by ring

end

variable? {H : Type*} [QuantumHilbertSpace H] =>
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {W : WeylSystem (Space.symplecticForm (n + n)) (H →L[ℂ] H)}

/-- The left Araki–Woods representation built from a regular Weyl system is regular. -/
lemma IsRegular.leftArakiWoods (hW : W.IsRegular) (ρ : Fin n → ℝ≥0) :
    (W.leftArakiWoods ρ).IsRegular :=
  hW.comp _ _

/-- The right Araki–Woods representation built from a regular Weyl system is regular. -/
lemma IsRegular.rightArakiWoods (hW : W.IsRegular) (ρ : Fin n → ℝ≥0) :
    (W.rightArakiWoods ρ).IsRegular :=
  hW.comp _ _

/-!

## B. The vacuum of the doubled system

-/

variable {Ω : H}

/-- In the left Araki–Woods representation with mean occupation numbers `ρ`, the vacuum `Ω` of the
doubled system is a quasi-free state with the covariance `Space.occupationCovariance ρ`. -/
lemma IsQuasiFree.leftArakiWoods (h : W.IsQuasiFree (Space.vacuumCovariance (n + n)) Ω)
    (ρ : Fin n → ℝ≥0) :
    (W.leftArakiWoods ρ).IsQuasiFree (Space.occupationCovariance ρ) Ω := fun x => by
  rw [leftArakiWoods_apply, h, Space.vacuumCovariance_arakiWoodsMap_self,
    Space.occupationCovariance_apply]
  congr 4
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-- In the right Araki–Woods representation with mean occupation numbers `ρ`, the vacuum `Ω` of the
doubled system is a quasi-free state with the covariance `Space.occupationCovariance ρ`. -/
lemma IsQuasiFree.rightArakiWoods (h : W.IsQuasiFree (Space.vacuumCovariance (n + n)) Ω)
    (ρ : Fin n → ℝ≥0) :
    (W.rightArakiWoods ρ).IsQuasiFree (Space.occupationCovariance ρ) Ω := fun x => by
  rw [rightArakiWoods_apply, h, Space.vacuumCovariance_arakiWoodsMap_self,
    Space.occupationCovariance_apply]
  congr 4
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  ring

/-!

## C. Mean occupation numbers

-/

/-- In the left Araki–Woods representation, the mean energy `(‖Q_i Ω‖² + ‖P_i Ω‖²)/2` of oscillator
`i` in the vacuum `Ω` of the doubled system is `ρ_i + 1/2`. So the oscillator holds `ρ_i` quanta on
average, above its zero-point energy `1/2`. Here `Q_i` and `P_i` are the field operators of the unit
vectors of position and momentum. -/
lemma IsQuasiFree.norm_generator_leftArakiWoods_sq_add
    (h : W.IsQuasiFree (Space.vacuumCovariance (n + n)) Ω) (ρ : Fin n → ℝ≥0) (i : Fin n) :
    (‖(W.leftArakiWoods ρ).generator (Space.basis i, 0)
        ⟨Ω, (h.leftArakiWoods ρ).mem_domain_generator _⟩‖ ^ 2 +
      ‖(W.leftArakiWoods ρ).generator (0, Space.basis i)
        ⟨Ω, (h.leftArakiWoods ρ).mem_domain_generator _⟩‖ ^ 2) / 2 = ρ i + 1 / 2 := by
  rw [(h.leftArakiWoods ρ).norm_generator_sq (Space.symplecticForm_isAlt n),
    (h.leftArakiWoods ρ).norm_generator_sq (Space.symplecticForm_isAlt n)]
  simp [Space.occupationCovariance_apply, Space.basis_apply]
  ring

/-!

## D. Realisation by wavefunctions

-/

/-- For any mean occupation numbers `ρ` of `n` oscillators, some wavefunction `Ω` of `2n`
coordinates is a quasi-free state with the covariance `Space.occupationCovariance ρ`. The Weyl
operators are those of the left Araki–Woods representation built from the Schrödinger
representation. -/
lemma exists_isQuasiFree_leftArakiWoods_schrodingerRepresentation (ρ : Fin n → ℝ≥0) :
    ∃ Ω, ((schrodingerRepresentation (n + n)).leftArakiWoods ρ).IsQuasiFree
      (Space.occupationCovariance ρ) Ω := by
  have := (schrodingerRepresentation_isIrreducible (n + n)).nontrivial
  obtain ⟨Ω, h⟩ := exists_isQuasiFree_vacuumCovariance
    (schrodingerRepresentation_isRegular (n + n))
  exact ⟨Ω, h.leftArakiWoods ρ⟩

end WeylSystem

end QuantumMechanics
