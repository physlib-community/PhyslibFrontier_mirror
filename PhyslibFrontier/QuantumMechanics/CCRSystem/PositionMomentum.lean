/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QuantumMechanics.CCRSystem.PolynomialCCRAlgebra
public import PhyslibFrontier.SpaceAndTime.Space.SymplecticForm
/-!

# Position and momentum in a system of canonical commutation relations

## i. Overview

A particle in `n` dimensions has the phase space `ℝ²ⁿ = ℝⁿ × ℝⁿ`, with the standard symplectic form
`Space.symplecticForm n`. A `CCRSystem` for this form has one field operator `A(q, p)` for each
phase-space vector `(q, p)`. The unit vectors of phase space give the position and momentum
operators
- `Q_j = A(e_j, 0)`, in Lean `A.position j`,
- `P_j = A(0, e_j)`, in Lean `A.momentum j`.

Here `e_j` is the `j`-th unit vector of `ℝⁿ`, in Lean `basis j`. We use units with `ℏ = 1`.

The operators `Q_j` and `P_j` are self-adjoint. They satisfy the canonical commutation relations of
the textbooks,
- `[Q_i, Q_j] = 0`,
- `[P_i, P_j] = 0`,
- `[Q_i, P_j] = i δ_ij 1`.

Every field operator is the combination `A(q, p) = q·Q + p·P`. Conversely, any self-adjoint
operators `Q_j` and `P_j` with these relations define a `CCRSystem`. The two forms of the canonical
commutation relations are therefore the same.

The polynomial CCR algebra of `ℝ²ⁿ` consists of the polynomials in the `Q_j` and `P_j`.

## ii. Key results

- `CCRSystem.position`, `CCRSystem.momentum` : the operators `Q_j` and `P_j`.
- `CCRSystem.position_commutation_momentum` : `[Q_i, P_j] = i δ_ij 1`.
- `CCRSystem.apply_eq_sum_position_momentum` : `A(q, p) = q·Q + p·P`.
- `CCRSystem.ext_position_momentum` : a CCR system is determined by its `Q_j` and `P_j`.
- `CCRSystem.ofPositionMomentum` : the CCR system of given operators `Q_j` and `P_j`.
- `CCRSystem.adjoin_position_momentum_ccrSystem` : the `Q_j` and `P_j` generate the polynomial CCR
  algebra.

## iii. Table of contents

- A. Position and momentum
- B. The canonical commutation relations
- C. The CCR system of given positions and momenta
- D. The polynomial CCR algebra

## iv. References

* M. Born and P. Jordan, Zur Quantenmechanik, Z. Phys. 34 (1925), 858–888, sections 3–4,
  pp. 863–864 (the canonical commutation relation between position and momentum).
  <https://doi.org/10.1007/BF01328531>. [ref: born_jordan_1925]
* B. C. Hall, Quantum Theory for Mathematicians, Section 14.2 (the canonical commutation
  relations of position and momentum). [ref: hall2013quantum]
* J. Dereziński, Introduction to Representations of the Canonical Commutation and Anticommutation
  Relations, Section 3.2 (the Schrödinger representation, with its position and momentum
  operators),
  <https://ar5iv.labs.arxiv.org/html/math-ph/0511030#Ch0.S3.SS2>. [ref: derezinski2006]
* Wikipedia contributors, Canonical commutation relation, introduction (the relations
  between the components of position and momentum, here `[Q_i, P_j] = i δ_ij` in units with
  `ℏ = 1`).
  <https://en.wikipedia.org/wiki/Canonical_commutation_relation>.
  [ref: wikipedia_canonical_commutation_relation]

-/

@[expose] public section

namespace QuantumMechanics

noncomputable section

open Complex Space

variable {n : ℕ} {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

namespace CCRSystem

variable (A : CCRSystem (symplecticForm n) 𝒜) (i j : Fin n)

/-!

## A. Position and momentum

-/

/-- The position operator along the `j`-th coordinate axis. It is the field operator of the unit
phase-space vector `(basis j, 0)`. -/
def position : 𝒜 := A (basis j, 0)

/-- The momentum operator along the `j`-th coordinate axis, in units with `ℏ = 1`. It is the field
operator of the unit phase-space vector `(0, basis j)`. -/
def momentum : 𝒜 := A (0, basis j)

lemma position_eq : A.position j = A (basis j, 0) := rfl

lemma momentum_eq : A.momentum j = A (0, basis j) := rfl

/-- The position operators are self-adjoint. -/
@[simp]
lemma star_position : star (A.position j) = A.position j := A.star_apply _

/-- The momentum operators are self-adjoint. -/
@[simp]
lemma star_momentum : star (A.momentum j) = A.momentum j := A.star_apply _

/-- Every field operator is a combination of the position and momentum operators. The coefficients
are the components of its phase-space vector `x`. -/
lemma apply_eq_sum_position_momentum (x : Space n × Space n) :
    A x = ∑ j, ((x.1 j : ℂ) • A.position j + (x.2 j : ℂ) • A.momentum j) := by
  have hx : x = ∑ j, (x.1 j • (basis j, 0) + x.2 j • (0, basis j)) := by
    refine Prod.ext ?_ ?_ <;>
      simpa [Prod.fst_sum, Prod.snd_sum] using (basis.sum_repr _).symm
  conv_lhs => rw [hx]
  simp only [position_eq, momentum_eq, map_sum, map_add, LinearMap.map_smul, Complex.coe_smul]

/-- Two CCR systems on `ℝ²ⁿ` with the same position and momentum operators are equal. -/
lemma ext_position_momentum {A B : CCRSystem (symplecticForm n) 𝒜}
    (hQ : ∀ j, A.position j = B.position j) (hP : ∀ j, A.momentum j = B.momentum j) : A = B :=
  ext fun x => by simp only [apply_eq_sum_position_momentum, hQ, hP]

/-!

## B. The canonical commutation relations

-/

/-- The position operators commute with each other. -/
lemma commute_position_position : Commute (A.position i) (A.position j) :=
  sub_eq_zero.1 <| (A.commutation_relation _ _).trans (by simp)

/-- The momentum operators commute with each other. -/
lemma commute_momentum_momentum : Commute (A.momentum i) (A.momentum j) :=
  sub_eq_zero.1 <| (A.commutation_relation _ _).trans (by simp)

/-- The commutator of the position operator along the `i`-th axis and the momentum operator along
the `j`-th axis is `I • 1` when the axes agree and zero otherwise. -/
lemma position_commutation_momentum :
    A.position i * A.momentum j - A.momentum j * A.position i = if i = j then I • 1 else 0 :=
  (A.commutation_relation _ _).trans (by split_ifs with h <;> simp [basis_apply, h, eq_comm])

/-!

## C. The CCR system of given positions and momenta

-/

variable [StarModule ℂ 𝒜]

/-- The CCR system on `ℝ²ⁿ` of given self-adjoint operators, the position `Q j` and the momentum
`P j` along each `j`-th axis. The positions commute with each other, and so do the momenta. The
commutator of a position and a momentum is `I • 1` along the same axis and zero otherwise. -/
def ofPositionMomentum (Q P : Fin n → 𝒜) (hQ : ∀ j, star (Q j) = Q j) (hP : ∀ j, star (P j) = P j)
    (hQQ : ∀ i j, Commute (Q i) (Q j)) (hPP : ∀ i j, Commute (P i) (P j))
    (hQP : ∀ i j, Q i * P j - P j * Q i = if i = j then I • 1 else 0) :
    CCRSystem (symplecticForm n) 𝒜 where
  toLinearMap :=
    { toFun x := ∑ j, ((x.1 j : ℂ) • Q j + (x.2 j : ℂ) • P j)
      map_add' x y := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Prod.fst_add, Prod.snd_add, Space.add_apply, ofReal_add, add_smul]
        abel
      map_smul' r x := by
        simp [Finset.smul_sum, mul_smul, Complex.coe_smul] }
  star_apply' x := by simp [hQ, hP]
  commutation_relation' x y := by
    have h (i j : Fin n) : ((x.1 i : ℂ) • Q i + (x.2 i : ℂ) • P i) *
        ((y.1 j : ℂ) • Q j + (y.2 j : ℂ) • P j) - ((y.1 j : ℂ) • Q j + (y.2 j : ℂ) • P j) *
          ((x.1 i : ℂ) • Q i + (x.2 i : ℂ) • P i) =
        if i = j then (I * (x.1 i * y.2 i - x.2 i * y.1 i)) • 1 else 0 := by
      have hPQ := hQP j i
      have hQP := hQP i j
      simp only [add_mul, mul_add, smul_mul_smul_comm]
      split_ifs at * with hij hji
      · subst hij
        linear_combination (norm := module) ((x.1 i * y.2 i : ℂ)) • hQP - (x.2 i * y.1 i : ℂ) • hPQ
      · exact absurd hij.symm hji
      · exact absurd (Eq.symm ‹_›) hij
      · linear_combination (norm := module) (x.1 i * y.2 j : ℂ) • hQP - (x.2 i * y.1 j : ℂ) • hPQ +
          (x.1 i * y.1 j : ℂ) • (hQQ i j).eq + (x.2 i * y.2 j : ℂ) • (hPP i j).eq
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (f := fun i j =>
      ((y.1 i : ℂ) • Q i + (y.2 i : ℂ) • P i) * ((x.1 j : ℂ) • Q j + (x.2 j : ℂ) • P j))]
    simp_rw [← Finset.sum_sub_distrib, h]
    simp [← Finset.sum_smul, ← Finset.mul_sum, Space.inner_eq_sum]

variable (Q P : Fin n → 𝒜) (hQ : ∀ j, star (Q j) = Q j) (hP : ∀ j, star (P j) = P j)
  (hQQ : ∀ i j, Commute (Q i) (Q j)) (hPP : ∀ i j, Commute (P i) (P j))
  (hQP : ∀ i j, Q i * P j - P j * Q i = if i = j then I • 1 else 0)

/-- The field operators of the CCR system of given position and momentum operators are the
combinations of these operators with the components of the phase-space vector `x` as
coefficients. -/
lemma ofPositionMomentum_apply (x : Space n × Space n) :
    ofPositionMomentum Q P hQ hP hQQ hPP hQP x =
      ∑ j, ((x.1 j : ℂ) • Q j + (x.2 j : ℂ) • P j) := rfl

/-- The CCR system of given position and momentum operators has the given position operator `Q j`
along the `j`-th axis. -/
@[simp]
lemma position_ofPositionMomentum :
    (ofPositionMomentum Q P hQ hP hQQ hPP hQP).position j = Q j := by
  simp [position_eq, ofPositionMomentum_apply, basis_apply]

/-- The CCR system of given position and momentum operators has the given momentum operator `P j`
along the `j`-th axis. -/
@[simp]
lemma momentum_ofPositionMomentum :
    (ofPositionMomentum Q P hQ hP hQQ hPP hQP).momentum j = P j := by
  simp [momentum_eq, ofPositionMomentum_apply, basis_apply]

/-!

## D. The polynomial CCR algebra

-/

/-- Every element of the polynomial CCR algebra of `ℝ²ⁿ` is a polynomial in the position and
momentum operators. -/
lemma adjoin_position_momentum_ccrSystem : Algebra.adjoin ℂ
    (Set.range (PolynomialCCRAlgebra.ccrSystem (symplecticForm n)).position ∪
      Set.range (PolynomialCCRAlgebra.ccrSystem (symplecticForm n)).momentum) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun p => ?_
  induction p using PolynomialCCRAlgebra.induction with
  | algebraMap c => exact algebraMap_mem _ c
  | ccrSystem x =>
    rw [apply_eq_sum_position_momentum]
    exact sum_mem fun j _ => add_mem
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inl ⟨j, rfl⟩)) _)
      (Subalgebra.smul_mem _ (Algebra.subset_adjoin (Or.inr ⟨j, rfl⟩)) _)
  | mul p q hp hq => exact mul_mem hp hq
  | add p q hp hq => exact add_mem hp hq

end CCRSystem

end

end QuantumMechanics
