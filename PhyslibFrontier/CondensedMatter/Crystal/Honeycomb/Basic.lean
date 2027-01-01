/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.IsReciprocalBasis
public import PhyslibFrontier.CondensedMatter.Crystal.Bravais.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
/-!

# The honeycomb lattice of graphene

## i. Overview

The carbon atoms of graphene form a honeycomb lattice in the plane. The honeycomb lattice is not a
Bravais lattice. Its translations form a triangular Bravais lattice. Each unit cell holds two
atoms, one on each of the two sublattices A and B.

The translations are labelled by two integers. With the carbon-carbon distance `a`, the
primitive vectors are `a₁ = (a/2)(3, √3)` and `a₂ = (a/2)(3, -√3)`. They are those of Eq. (1) of
Castro Neto et al.
The atom of sublattice A in the reference cell sits at the origin. The atom of sublattice B sits
at `δ₃ = -a(1, 0)`, one of the nearest-neighbour vectors of Eq. (4). The other two
nearest-neighbour vectors are `δ₁ = (a/2)(1, √3)` and `δ₂ = (a/2)(1, -√3)`. They lead from the
same atom of sublattice A to the atoms of sublattice B in the cells translated by `a₁` and by `a₂`.

The reciprocal lattice depends only on the translations. So the honeycomb lattice has the
reciprocal lattice of its triangular Bravais lattice.

## ii. Key results

- `Crystal.HoneycombSublattice` : the two sublattices A and B of the honeycomb lattice.
- `Crystal.honeycomb` : the honeycomb crystal, with two sites in each cell of a two-dimensional
  lattice of translations.
- `Crystal.Embedding.honeycomb` : the honeycomb lattice of graphene in the plane, with the
  carbon-carbon distance `a`.
- `Crystal.Embedding.position_honeycomb_B_sub_position_honeycomb_A` : the three nearest-neighbour
  vectors of Eq. (4) lead from an atom of sublattice A to atoms of sublattice B.
- `Crystal.Embedding.isSpaceFilling_honeycomb` : the honeycomb lattice fills the plane.
- `Crystal.Embedding.reciprocalLattice_honeycomb_eq_reciprocalLattice_ofVectors` : the honeycomb
  lattice has the reciprocal lattice of its triangular Bravais lattice.

## iii. Table of contents

- A. The sublattices and the crystal
- B. The honeycomb lattice in the plane
- C. Nearest-neighbour vectors
- D. Filling the plane
- E. The reciprocal lattice

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eqs. (1) and (4) (the primitive vectors of graphene and
  its nearest-neighbour vectors),
  <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>. [ref: castro_neto_graphene_2009]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 4 (the honeycomb lattice as a
  triangular Bravais lattice with a two-point basis). [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

open scoped Real RealInnerProductSpace

/-! ## A. The sublattices and the crystal -/

/-- The two sublattices of the honeycomb lattice. Each cell holds one atom of sublattice A and one
atom of sublattice B. -/
inductive HoneycombSublattice
  /-- Sublattice A. -/
  | A
  /-- Sublattice B. -/
  | B
  deriving DecidableEq, Fintype, Inhabited

/-- The honeycomb crystal. Its translations are labelled by two integers. Each cell holds one
site of each of the sublattices A and B. -/
def honeycomb : Crystal (Fin 2 → ℤ) := Crystal.ofUnitCell (Fin 2 → ℤ) HoneycombSublattice

/-- The sites of a cell of the honeycomb crystal can be compared. -/
instance : DecidableEq honeycomb.UnitCell := inferInstanceAs (DecidableEq HoneycombSublattice)

/-- A cell of the honeycomb crystal has finitely many sites. -/
instance : Fintype honeycomb.UnitCell := inferInstanceAs (Fintype HoneycombSublattice)

lemma sum_honeycomb_unitCell {M : Type*} [AddCommMonoid M] (f : honeycomb.UnitCell → M) :
    ∑ i, f i = f HoneycombSublattice.A + f HoneycombSublattice.B := by
  let F : HoneycombSublattice → M := f
  have h : (Finset.univ : Finset HoneycombSublattice) = {.A, .B} := by decide
  exact (congrArg (fun s : Finset HoneycombSublattice => ∑ i ∈ s, F i) h).trans
    (by simp; rfl)

namespace Embedding

/-! ## B. The honeycomb lattice in the plane -/

/-- The honeycomb lattice of graphene in the plane, with the carbon-carbon distance `a`. The
primitive vectors are `a₁ = (a/2)(3, √3)` and `a₂ = (a/2)(3, -√3)` of Eq. (1) of Castro Neto et al.
The site of sublattice A in the reference cell is at the origin. The site of sublattice B is at
`δ₃ = -a(1, 0)`, one of the nearest-neighbour vectors of Eq. (4). -/
noncomputable def honeycomb (a : ℝ) : Embedding honeycomb (EuclideanSpace ℝ (Fin 2)) where
  vector := (ofVectors ![!₂[3 * a / 2, √3 * a / 2], !₂[3 * a / 2, -(√3 * a / 2)]]).vector
  basis
    | .A => 0
    | .B => !₂[-a, 0]

variable (a : ℝ)

/-- The translations of the honeycomb lattice are those of the triangular Bravais lattice with the
primitive vectors `a₁` and `a₂` of Eq. (1). -/
lemma vector_honeycomb_eq_vector_ofVectors :
    (honeycomb a).vector =
      (ofVectors ![!₂[3 * a / 2, √3 * a / 2], !₂[3 * a / 2, -(√3 * a / 2)]]).vector := rfl

/-- With the carbon-carbon distance `a`, the translation with integer coordinates `n` moves the
honeycomb lattice by `(3a/2 (n 0 + n 1), √3a/2 (n 0 - n 1))`. -/
lemma vector_honeycomb (n : Fin 2 → ℤ) :
    (honeycomb a).vector n = !₂[3 * a / 2 * (n 0 + n 1), √3 * a / 2 * (n 0 - n 1)] := by
  rw [vector_honeycomb_eq_vector_ofVectors, vector_ofVectors]
  ext i
  fin_cases i <;> simp [Fin.sum_univ_two, ← Int.cast_smul_eq_zsmul ℝ] <;> ring

/-- With the carbon-carbon distance `a`, the first basis translation of the honeycomb lattice
moves it by the primitive vector `a₁ = (a/2)(3, √3)` of Eq. (1), and the second by
`a₂ = (a/2)(3, -√3)`. -/
lemma vector_honeycomb_basisFun (j : Fin 2) :
    (honeycomb a).vector (Pi.basisFun ℤ (Fin 2) j) =
      ![!₂[3 * a / 2, √3 * a / 2], !₂[3 * a / 2, -(√3 * a / 2)]] j := by
  rw [vector_honeycomb_eq_vector_ofVectors, vector_ofVectors_basisFun]

/-- With the carbon-carbon distance `a`, the scalar product of a vector `q` of the plane with the
primitive vector `a₁` is `a/2 (3 q 0 + √3 q 1)`. -/
lemma inner_vector_honeycomb_one_zero (q : EuclideanSpace ℝ (Fin 2)) :
    ⟪q, (honeycomb a).vector ![1, 0]⟫ = a / 2 * (3 * q 0 + √3 * q 1) := by
  simp [vector_honeycomb, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- With the carbon-carbon distance `a`, the scalar product of a vector `q` of the plane with the
primitive vector `a₂` is `a/2 (3 q 0 - √3 q 1)`. -/
lemma inner_vector_honeycomb_zero_one (q : EuclideanSpace ℝ (Fin 2)) :
    ⟪q, (honeycomb a).vector ![0, 1]⟫ = a / 2 * (3 * q 0 - √3 * q 1) := by
  simp [vector_honeycomb, PiLp.inner_apply, Fin.sum_univ_two]
  ring

/-- The site of sublattice A in the cell `n` is at the vector of the translation `n`. -/
lemma position_honeycomb_A (n : Fin 2 → ℤ) :
    (honeycomb a).position ⟨n, HoneycombSublattice.A⟩ = (honeycomb a).vector n := by
  simp [position, honeycomb]

/-- With the carbon-carbon distance `a`, the site of sublattice B in the cell `n` is at the vector
of the translation `n` plus `δ₃ = -a(1, 0)`. -/
lemma position_honeycomb_B (n : Fin 2 → ℤ) :
    (honeycomb a).position ⟨n, HoneycombSublattice.B⟩ = (honeycomb a).vector n + !₂[-a, 0] := by
  simp [position, honeycomb]

/-! ## C. Nearest-neighbour vectors -/

/-- The sites of sublattice B in the cells `(1, 0)`, `(0, 1)` and `0` lie at the
nearest-neighbour vectors `δ₁`, `δ₂` and `δ₃` of Eq. (4) from the site of sublattice A in the
cell `0`. -/
lemma position_honeycomb_B_sub_position_honeycomb_A :
    (honeycomb a).position ⟨![1, 0], HoneycombSublattice.B⟩ -
        (honeycomb a).position ⟨0, HoneycombSublattice.A⟩ = !₂[a / 2, √3 * a / 2] ∧
      (honeycomb a).position ⟨![0, 1], HoneycombSublattice.B⟩ -
        (honeycomb a).position ⟨0, HoneycombSublattice.A⟩ = !₂[a / 2, -(√3 * a / 2)] ∧
      (honeycomb a).position ⟨0, HoneycombSublattice.B⟩ -
        (honeycomb a).position ⟨0, HoneycombSublattice.A⟩ = !₂[-a, 0] := by
  simp only [position_honeycomb_A, position_honeycomb_B, vector_honeycomb]
  refine ⟨?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp <;> ring

/-- With carbon-carbon distance `a`, the squared separation of honeycomb sites on opposite
sublattices is a quadratic polynomial in the relative cell coordinates. -/
lemma dist_position_honeycomb_A_B_sq (m n : Fin 2 → ℤ) :
    dist ((honeycomb a).position ⟨m, HoneycombSublattice.A⟩)
      ((honeycomb a).position ⟨n, HoneycombSublattice.B⟩) ^ 2 =
      a ^ 2 + 3 * a ^ 2 / 2 * ↑((n 0 - m 0) * (n 0 - m 0 - 1) +
        (n 1 - m 1) * (n 1 - m 1 - 1) +
        (n 0 - m 0 + (n 1 - m 1)) * (n 0 - m 0 + (n 1 - m 1) - 1)) := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, position_honeycomb_A,
      position_honeycomb_B, vector_honeycomb, vector_honeycomb]
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, PiLp.sub_apply, Matrix.cons_val_zero, PiLp.add_apply,
    inner_self_eq_norm_sq_to_K, Real.norm_eq_abs, RCLike.ofReal_real_eq_id, id_eq, sq_abs,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, add_zero, Int.cast_add, Int.cast_mul,
    Int.cast_sub, Int.cast_one]
  ring_nf
  simp only [Fin.isValue, Nat.ofNat_nonneg, Real.sq_sqrt, one_div]
  ring

/-- Distinct honeycomb sites on the same sublattice are farther apart than the
carbon-carbon distance `a`. -/
lemma lt_dist_position_honeycomb_of_label_eq {a : ℝ} (ha : 0 < a)
    {x y : Crystal.honeycomb.Site} (hne : x ≠ y) (hl : x.label = y.label) :
    a < dist ((honeycomb a).position x) ((honeycomb a).position y) := by
  let n := x.cell - y.cell
  have hn : n ≠ 0 := sub_ne_zero.mpr fun h => hne (Site.ext h hl)
  have hq : 1 ≤ n 0 ^ 2 + n 0 * n 1 + n 1 ^ 2 := by
    have hp : 0 < n 0 ^ 2 + n 1 ^ 2 := by
      simp only [ne_eq, funext_iff, Fin.forall_fin_two, Pi.zero_apply] at hn
      by_cases h : n 0 = 0
      · have : n 1 ≠ 0 := by omega
        positivity
      · positivity
    have := sq_nonneg (n 0 + n 1)
    nlinarith
  have hr : (1 : ℝ) ≤ (n 0 : ℝ) ^ 2 + n 0 * (n 1 : ℝ) + (n 1 : ℝ) ^ 2 := by
    exact_mod_cast hq
  rw [← sq_lt_sq₀ ha.le dist_nonneg, dist_eq_norm, position, position, hl,
    add_sub_add_right_eq_sub, ← map_sub, vector_honeycomb, ← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [Fin.isValue, Pi.sub_apply, Int.cast_sub, Matrix.cons_val_zero,
    inner_self_eq_norm_sq_to_K, norm_mul, norm_div, Real.norm_ofNat, Real.norm_eq_abs,
    RCLike.ofReal_real_eq_id, id_eq, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring_nf
  simp only [sq_abs, Fin.isValue, Nat.ofNat_nonneg, Real.sq_sqrt, one_div]
  simp [n] at hr
  nlinarith [mul_le_mul_of_nonneg_left hr (sq_nonneg a)]

/-! ## D. Filling the plane -/

variable {a}

/-- The primitive vectors `a₁` and `a₂` of the honeycomb lattice are not parallel. -/
lemma linearIndependent_vector_honeycomb_comp_basisFun (ha : a ≠ 0) :
    LinearIndependent ℝ ((honeycomb a).vector ∘ Pi.basisFun ℤ (Fin 2)) := by
  rw [show (honeycomb a).vector ∘ Pi.basisFun ℤ (Fin 2) = _ from
    funext (vector_honeycomb_basisFun a), LinearIndependent.pair_iff]
  intro s t hst
  have h₀ := congrArg (· 0) hst
  have h₁ := congrArg (· 1) hst
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h₀ h₁
  have hsum : (s + t) * a = 0 := by linear_combination 2 / 3 * h₀
  have hdiff : (s - t) * (√3 * a) = 0 := by linear_combination 2 * h₁
  simp [ha] at hsum hdiff
  constructor <;> linarith

/-- The honeycomb lattice of graphene fills the plane. -/
lemma isSpaceFilling_honeycomb (ha : a ≠ 0) : (honeycomb a).IsSpaceFilling := by
  rw [(honeycomb a).isSpaceFilling_iff (Pi.basisFun ℤ (Fin 2)).addSubgroupClosure_range_eq_top,
    ← Set.range_comp]
  exact (linearIndependent_vector_honeycomb_comp_basisFun ha).span_eq_top_of_card_eq_finrank
    (by simp)

/-! ## E. The reciprocal lattice -/

variable (a) in
/-- The honeycomb lattice has the reciprocal lattice of its triangular Bravais lattice. -/
lemma reciprocalLattice_honeycomb_eq_reciprocalLattice_ofVectors :
    (honeycomb a).reciprocalLattice =
    (ofVectors ![!₂[3 * a / 2, √3 * a / 2], !₂[3 * a / 2, -(√3 * a / 2)]]).reciprocalLattice :=
  rfl

end Embedding

end Physlib.CondensedMatter.Crystal
