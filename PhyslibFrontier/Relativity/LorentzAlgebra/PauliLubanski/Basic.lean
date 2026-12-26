/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzAlgebra.ExponentialMap
/-!

# The Pauli–Lubanski vector at a fixed four-momentum

## i. Overview

The Pauli–Lubanski vector `W^μ = ½ ε^{μνρσ} M_{νρ} P_σ` combines the Lorentz generators `M_{νρ}`
with the four-momentum `P_σ`. In Wigner's classification its square, a Casimir of the Poincaré
algebra, gives the spin of a massive particle. For a massless particle of definite helicity the
vector itself is the helicity times the four-momentum.

On states of a definite four-momentum `p` the momentum operators act by the numbers `p^σ`. There
the Pauli–Lubanski vector is a combination of Lorentz generators alone. We define this combination,
`lorentzAlgebra.pauliLubanski p μ`, as an element of Physlib's Lorentz algebra. Its components are
`W⁰ = p⃗ · J⃗` and `W⃗ = p⁰ J⃗ - p⃗ × K⃗`. Here `J_i` is the rotation generator `rotation i` and
`K_i` is the boost generator `boost i`. Physlib's generators are real matrices, so no factor `i`
appears.

Every component annihilates `p`. So it generates Lorentz transformations that leave `p` unchanged,
the little group of `p`.

## ii. Key results

- `lorentzAlgebra.pauliLubanski` : the Pauli–Lubanski vector at a fixed four-momentum, as Lorentz
  generators.
- `lorentzAlgebra.pauliLubanski_mulVec_eq_zero` : each component annihilates the four-momentum.
- `lorentzAlgebra.exp_smul_pauliLubanski_mem_stabilizer` : each component generates
  transformations in the little group of the four-momentum.
- `lorentzAlgebra.sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero` : the Pauli–Lubanski vector is
  orthogonal to the four-momentum.

## iii. Table of contents

- A. The Pauli–Lubanski vector
- B. Linearity in the four-momentum
- C. Generators of the little group

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.2 (the Pauli–Lubanski vector).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS2>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Pauli–Lubanski pseudovector, section Little group (the components in
  terms of rotation and boost generators).
  <https://en.wikipedia.org/wiki/Pauli%E2%80%93Lubanski_pseudovector#Little_group>.
  [ref: wikipedia_pauli_lubanski]

-/

@[expose] public section

attribute [local instance] Matrix.linftyOpNormedAlgebra
attribute [local instance] Matrix.linftyOpNormedRing
attribute [local instance] Matrix.instCompleteSpace

open Matrix

namespace lorentzAlgebra

open Lorentz.Vector

/-!

## A. The Pauli–Lubanski vector

-/

/-- The Pauli–Lubanski vector on states of a fixed four-momentum `p`, as Lorentz generators. Its
time component is `p⃗ · J⃗` and its spatial part is `p⁰ J⃗ - p⃗ × K⃗`, with `J_i` the rotation
generator `rotation i` and `K_i` the boost generator `boost i`. The cross product is written out
with the cyclic indices `i + 1` and `i + 2` modulo `3`. -/
noncomputable def pauliLubanski (p : Lorentz.Vector 3) : Fin 1 ⊕ Fin 3 → lorentzAlgebra
  | Sum.inl _ => ∑ i, p (Sum.inr i) • rotation i
  | Sum.inr i => p (Sum.inl 0) • rotation i - p (Sum.inr (i + 1)) • boost (i + 2) +
      p (Sum.inr (i + 2)) • boost (i + 1)

/-- The time component of the Pauli–Lubanski vector is the dot product `p⃗ · J⃗` of the spatial
momentum with the rotation generators. -/
lemma pauliLubanski_inl (p : Lorentz.Vector 3) (μ : Fin 1) :
    pauliLubanski p (Sum.inl μ) = ∑ i, p (Sum.inr i) • rotation i := rfl

/-- The spatial part of the Pauli–Lubanski vector is `p⁰ J⃗ - p⃗ × K⃗`, with `J_i` the rotation
generators and `K_i` the boost generators. -/
lemma pauliLubanski_inr (p : Lorentz.Vector 3) (i : Fin 3) :
    pauliLubanski p (Sum.inr i) = p (Sum.inl 0) • rotation i -
      p (Sum.inr (i + 1)) • boost (i + 2) + p (Sum.inr (i + 2)) • boost (i + 1) := rfl

/-!

## B. Linearity in the four-momentum

-/

/-- The Pauli–Lubanski vector is additive in the four-momentum. -/
lemma pauliLubanski_add (p q : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (p + q) μ = pauliLubanski p μ + pauliLubanski q μ := by
  rcases μ with μ | i
  · simp only [pauliLubanski_inl, Lorentz.Vector.apply_add, _root_.add_smul, Finset.sum_add_distrib]
  · simp only [pauliLubanski_inr, Lorentz.Vector.apply_add, _root_.add_smul]
    abel

/-- Rescaling the four-momentum rescales the Pauli–Lubanski vector by the same factor. -/
lemma pauliLubanski_smul (a : ℝ) (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    pauliLubanski (a • p) μ = a • pauliLubanski p μ := by
  rcases μ with μ | i
  · simp only [pauliLubanski_inl, Lorentz.Vector.apply_smul, Finset.smul_sum, smul_smul]
  · simp only [pauliLubanski_inr, Lorentz.Vector.apply_smul]
    module

/-- The Pauli–Lubanski vector vanishes at zero four-momentum. -/
@[simp]
lemma pauliLubanski_zero (μ : Fin 1 ⊕ Fin 3) : pauliLubanski 0 μ = 0 := by
  rw [← zero_smul ℝ (0 : Lorentz.Vector 3), pauliLubanski_smul, zero_smul]

/-!

## C. Generators of the little group

-/

/-- Each component of the Pauli–Lubanski vector annihilates the four-momentum. -/
lemma pauliLubanski_mulVec_eq_zero (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) :
    (pauliLubanski p μ).1 *ᵥ p.val = 0 := by
  ext ν
  fin_cases μ <;> fin_cases ν <;>
    simp [pauliLubanski_inl, pauliLubanski_inr, mulVec, dotProduct, Fin.sum_univ_three,
      rotation_val, boost_val, rotationGenerator, boostGenerator] <;> ring

/-- The finite Lorentz transformations generated by a component of the Pauli–Lubanski vector lie in
the little group of the four-momentum. -/
lemma exp_smul_pauliLubanski_mem_stabilizer (p : Lorentz.Vector 3) (μ : Fin 1 ⊕ Fin 3) (t : ℝ) :
    (⟨⟨NormedSpace.exp (t • pauliLubanski p μ).1, exp_mem_lorentzGroup _⟩,
      exp_mem_restricted_lorentzGroup _⟩ : LorentzGroup.restricted 3) ∈
      MulAction.stabilizer (LorentzGroup.restricted 3) p :=
  exp_mem_stabilizer_of_mulVec_eq_zero _ <| by
    rw [SetLike.val_smul, Matrix.smul_mulVec, pauliLubanski_mulVec_eq_zero, _root_.smul_zero]

/-- The Pauli–Lubanski vector is orthogonal to the four-momentum in the Minkowski metric. -/
lemma sum_minkowskiMatrix_mul_smul_pauliLubanski_eq_zero (p : Lorentz.Vector 3) :
    ∑ μ, (minkowskiMatrix μ μ * p μ) • pauliLubanski p μ = 0 := by
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, Fin.sum_univ_three,
    minkowskiMatrix.inl_0_inl_0, minkowskiMatrix.inr_i_inr_i, pauliLubanski_inl,
    pauliLubanski_inr, Fin.default_eq_zero, Fin.isValue, Fin.reduceAdd]
  module

end lorentzAlgebra
