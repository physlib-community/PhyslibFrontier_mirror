/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.ReciprocalLattice
public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
/-!

# The Bloch phases of a wave vector

## i. Overview

A plane wave with wave vector `k` is multiplied by the phase `exp (I * ⟪k, R.vector a⟫)` when it is
moved by the translation `a` of a crystal with embedding `R`. These phases are the Bloch phases of
the wave vector `k`. By Bloch's theorem, the energy eigenstates of an electron in the crystal can be
chosen so that each has a definite wave vector `k`. A translation of the crystal then multiplies
such an eigenstate by the Bloch phase of `k`.

The phase of a combined translation is the product of the phases of its parts. The phases of a sum
of two wave vectors are the products of their phases.

The Bloch phases do not determine the wave vector. Two wave vectors have the same Bloch phases
exactly when they differ by a vector of the reciprocal lattice. The energy bands of a crystal
therefore repeat with the periodicity of the reciprocal lattice.

## ii. Key results

- `Crystal.Embedding.blochPhase` : the phases of a wave vector under the translations of the
  crystal.
- `Crystal.Embedding.exp_inner_position_vadd` : a plane wave is multiplied by its Bloch phase under
  a translation of the crystal.
- `Crystal.Embedding.blochPhase_eq_blochPhase_iff` : two wave vectors have the same Bloch phases
  exactly when they differ by a reciprocal lattice vector.
- `Crystal.Embedding.blochPhase_ofVectors` : the Bloch phases of a Bravais lattice, in terms of its
  primitive vectors.

## iii. Table of contents

- A. The Bloch phases
- B. Adding wave vectors
- C. Wave vectors with the same Bloch phases
- D. Bravais lattices

## iv. References

* F. Bloch, Über die Quantenmechanik der Elektronen in Kristallgittern, Z. Phys. 52 (1929),
  555–600, § 1 (eigenfunctions in a triply periodic potential as a plane wave times a
  lattice-periodic function), <https://doi.org/10.1007/BF01339455>. [ref: bloch_1929]
* F. Göhmann, Introduction to Solid State Physics, lecture L5, Section 5.1, Eqs. (5.5) to (5.8)
  (the phases of the lattice translations and Bloch's theorem),
  <https://arxiv.org/html/2101.01780#S5.SS1>. [ref: goehmann_solid_state_2021]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 8 (Bloch's theorem).
  [ref: ashcroft_mermin_1976]
* Wikipedia contributors, Bloch's theorem, introduction, which credits the theorem to Bloch (1929).
  <https://en.wikipedia.org/wiki/Bloch%27s_theorem>. [ref: wikipedia_blochs_theorem]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open Complex
open scoped Real RealInnerProductSpace

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)

/-! ## A. The Bloch phases -/

/-- The Bloch phases of a wave vector in a crystal. They assign to each translation of the crystal
the phase by which it multiplies the plane wave with this wave vector. They are named after
Felix Bloch (Bloch 1929). By Bloch's theorem (Bloch 1929; Göhmann, Section 5.1), the energy
eigenstates of an electron in the crystal can be chosen so that each has a definite wave vector.
A translation of the crystal then multiplies such an eigenstate by the Bloch phase of its wave
vector. -/
noncomputable def blochPhase (k : E) : AddChar G Circle where
  toFun a := Circle.exp ⟪k, R.vector a⟫
  map_zero_eq_one' := by simp
  map_add_eq_mul' a a' := by rw [map_add, inner_add_right, Circle.exp_add]

/-- The Bloch phase of a wave vector for a translation is the phase whose angle is the inner
product of the wave vector with the vector of the translation. -/
lemma blochPhase_apply (k : E) (a : G) : R.blochPhase k a = Circle.exp ⟪k, R.vector a⟫ := rfl

/-- The Bloch phase for a fixed translation varies continuously with the wave vector. -/
lemma continuous_blochPhase_apply (a : G) : Continuous fun k => R.blochPhase k a := by
  simp only [blochPhase_apply]
  fun_prop

/-- The Bloch phase of a wave vector `k` for a translation `a`, as a complex number, is
`exp (I * ⟪k, R.vector a⟫)`. -/
lemma coe_blochPhase_apply (k : E) (a : G) :
    (R.blochPhase k a : ℂ) = exp (I * ⟪k, R.vector a⟫) := by
  rw [blochPhase_apply, Circle.coe_exp, mul_comm]

/-- The value of a plane wave at a translated site is its value at the original site times the
Bloch phase of the translation. -/
lemma exp_inner_position_vadd (k : E) (a : G) (x : C.Site) :
    exp (I * ⟪k, R.position (a +ᵥ x)⟫) = R.blochPhase k a * exp (I * ⟪k, R.position x⟫) := by
  rw [coe_blochPhase_apply, position_vadd, inner_add_right, ofReal_add, mul_add, exp_add]

/-! ## B. Adding wave vectors -/

/-- A wave with wave vector zero is unchanged by every translation. -/
@[simp] lemma blochPhase_zero : R.blochPhase 0 = 1 := by
  ext a
  simp [blochPhase_apply]

/-- The Bloch phases of the sum of two wave vectors are the products of their Bloch phases. -/
lemma blochPhase_add (k k' : E) :
    R.blochPhase (k + k') = R.blochPhase k * R.blochPhase k' := by
  ext a
  simp [blochPhase_apply, inner_add_left, Circle.exp_add]

/-- The Bloch phases of the opposite wave vector are the inverse phases. -/
lemma blochPhase_neg (k : E) : R.blochPhase (-k) = (R.blochPhase k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← blochPhase_add, neg_add_cancel, blochPhase_zero])

/-- The Bloch phases of the difference of two wave vectors are the quotients of their Bloch
phases. -/
lemma blochPhase_sub (k k' : E) :
    R.blochPhase (k - k') = R.blochPhase k / R.blochPhase k' := by
  rw [sub_eq_add_neg, blochPhase_add, blochPhase_neg, div_eq_mul_inv]

/-! ## C. Wave vectors with the same Bloch phases -/

/-- The Bloch phases of a wave vector are all `1` exactly when the wave vector is in the reciprocal
lattice. -/
lemma blochPhase_eq_one_iff {k : E} : R.blochPhase k = 1 ↔ k ∈ R.reciprocalLattice := by
  simp [mem_reciprocalLattice_iff_exp_eq_one, DFunLike.ext_iff, Circle.ext_iff,
    coe_blochPhase_apply]

/-- Two wave vectors have the same Bloch phases exactly when they differ by a reciprocal lattice
vector. -/
lemma blochPhase_eq_blochPhase_iff {k k' : E} :
    R.blochPhase k = R.blochPhase k' ↔ k - k' ∈ R.reciprocalLattice := by
  rw [← blochPhase_eq_one_iff, blochPhase_sub, div_eq_one]

/-- The Bloch phases of the primitive translations determine all Bloch phases. -/
lemma blochPhase_eq_blochPhase_iff_of_basis {ι : Type*} (B : Module.Basis ι ℤ G)
    {k q : E} : R.blochPhase k = R.blochPhase q ↔
      ∀ i, R.blochPhase k (B i) = R.blochPhase q (B i) := by
  rw [blochPhase_eq_blochPhase_iff, R.mem_reciprocalLattice_iff_of_basis B]
  refine forall_congr' fun i => ?_
  rw [blochPhase_apply, blochPhase_apply, ← div_eq_one, ← Circle.exp_sub,
    ← inner_sub_left, Circle.exp_eq_one]
  exact exists_congr fun n => by rw [mul_comm (2 * π)]

/-- The Bloch phases of a wave vector do not change when a reciprocal lattice vector is added
to it. -/
lemma blochPhase_add_of_mem_reciprocalLattice (k : E) {g : E} (hg : g ∈ R.reciprocalLattice) :
    R.blochPhase (k + g) = R.blochPhase k := by
  rw [blochPhase_add, R.blochPhase_eq_one_iff.2 hg, mul_one]

/-- The Bloch phases of a wave vector do not change when a reciprocal lattice vector is subtracted
from it. -/
lemma blochPhase_sub_of_mem_reciprocalLattice (k : E) {g : E} (hg : g ∈ R.reciprocalLattice) :
    R.blochPhase (k - g) = R.blochPhase k := by
  rw [blochPhase_sub, R.blochPhase_eq_one_iff.2 hg, div_one]

/-! ## D. Bravais lattices -/

/-- In a Bravais lattice with primitive vectors `v j`, the Bloch phase of a wave vector `k` for the
translation with integer coordinates `n j` is the product of the phases of the primitive vectors to
the powers `n j`. -/
lemma blochPhase_ofVectors {d : ℕ} (v : Fin d → E) (k : E) (n : Fin d → ℤ) :
    (ofVectors v).blochPhase k n = ∏ j, Circle.exp ⟪k, v j⟫ ^ n j := by
  have h : ⟪k, (ofVectors v).vector n⟫ = ∑ j, n j * ⟪k, v j⟫ := by
    simp [vector_ofVectors, inner_sum, ← Int.cast_smul_eq_zsmul ℝ, real_inner_smul_right]
  rw [blochPhase_apply, h]
  refine (congrArg Additive.toMul (map_sum Circle.expHom _ _)).trans ?_
  simp [toMul_sum]

end Physlib.CondensedMatter.Crystal.Embedding
