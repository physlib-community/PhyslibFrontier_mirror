/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.ReciprocalVector
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.FirstBrillouinZone
/-!

# The Dirac points of graphene

## i. Overview

The two energy bands of graphene touch at the corners of the first Brillouin zone. Up to
reciprocal lattice vectors there are two such points, the Dirac points `K` and `K'`. Near each of
them the bands form a Dirac cone. The electrons with wave vectors near
`K`, or near `K'`, form a valley. With the carbon-carbon distance `a`, the Dirac points are
`K = (2π/3a, 2π/(3√3a))` and `K' = (2π/3a, -2π/(3√3a))`. They are those of Eq. (3) of
Castro Neto et al.

The two Dirac points have different Bloch phases. So the two valleys are distinct. Time reversal
turns the wave vector `k` into `-k`. The wave vector `-K` has the same Bloch phases as `K'`. So
time reversal exchanges the two valleys.

Both Dirac points lie in the first Brillouin zone, on its boundary. The Dirac point `K` is as far
from the origin as from the reciprocal lattice vectors `b₁` and `b₁ + b₂`. So it is a corner of
the hexagonal zone. The same holds for `K'`, with `b₂` and `b₁ + b₂`.

## ii. Key results

- `Crystal.HoneycombValley` : the two valleys `K` and `K'` of graphene.
- `Crystal.Embedding.honeycombDiracPoint` : the Dirac point of each valley.
- `Crystal.Embedding.blochPhase_honeycombDiracPoint_K_ne_K'` : the two Dirac points have different
  Bloch phases.
- `Crystal.Embedding.blochPhase_neg_honeycombDiracPoint_K` : time reversal exchanges the valleys.
- `Crystal.Embedding.coe_blochPhase_honeycombDiracPoint_K_apply_one_zero` and
  `Crystal.Embedding.coe_blochPhase_honeycombDiracPoint_K_apply_zero_one` : the Bloch phases of `K`
  for the two primitive translations.
- `Crystal.Embedding.honeycombDiracPoint_mem_firstBrillouinZone` : the Dirac points lie in the
  first Brillouin zone.
- `Crystal.Embedding.norm_honeycombDiracPoint_sub_sum_honeycombReciprocalVector_eq_norm`,
  `Crystal.Embedding.norm_honeycombDiracPoint_K_sub_honeycombReciprocalVector_zero_eq_norm` and
  `Crystal.Embedding.norm_honeycombDiracPoint_K'_sub_honeycombReciprocalVector_one_eq_norm` : each
  Dirac point is equally far from three points of the reciprocal lattice. So it is a corner of the
  first Brillouin zone.

## iii. Table of contents

- A. The valleys and their Dirac points
- B. The Bloch phases of the Dirac points
- C. The Dirac points in the first Brillouin zone

## iv. References

* P. R. Wallace, The band theory of graphite, Phys. Rev. 71 (1947), 622–634, Section II,
  Eqs. (2.4)–(2.7) (tight-binding electronic band structure of a single hexagonal layer and band
  touching at the corners of the hexagonal Brillouin zone),
  <https://doi.org/10.1103/PhysRev.71.622>. [ref: wallace_1947]
* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (3) (the Dirac points at the corners of the Brillouin
  zone of graphene), <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>.
  [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

open scoped Real RealInnerProductSpace

/-! ## A. The valleys and their Dirac points -/

/-- The two valleys of graphene, named after their Dirac points `K` and `K'`. -/
inductive HoneycombValley
  /-- The valley of the Dirac point `K`. -/
  | K
  /-- The valley of the Dirac point `K'`. -/
  | K'
  deriving DecidableEq, Fintype, Inhabited

namespace Embedding

/-- The Dirac points `K = (2π/3a, 2π/(3√3a))` and `K' = (2π/3a, -2π/(3√3a))` of graphene with the
carbon-carbon distance `a` (Wallace 1947; Castro Neto et al., Section II.A, Eq. (3)). -/
noncomputable def honeycombDiracPoint (a : ℝ) : HoneycombValley → EuclideanSpace ℝ (Fin 2)
  | .K => !₂[2 * π / (3 * a), 2 * π / (3 * √3 * a)]
  | .K' => !₂[2 * π / (3 * a), -(2 * π / (3 * √3 * a))]

variable {a : ℝ}

/-- With the carbon-carbon distance `a`, the Dirac point `K` is `(2π/3a, 2π/(3√3a))`. -/
@[simp] lemma honeycombDiracPoint_K :
    honeycombDiracPoint a .K = !₂[2 * π / (3 * a), 2 * π / (3 * √3 * a)] := rfl

/-- With the carbon-carbon distance `a`, the Dirac point `K'` is `(2π/3a, -2π/(3√3a))`. -/
@[simp] lemma honeycombDiracPoint_K' :
    honeycombDiracPoint a .K' = !₂[2 * π / (3 * a), -(2 * π / (3 * √3 * a))] := rfl

/-! ## B. The Bloch phases of the Dirac points -/

/-- The Dirac points `K` and `K'` of graphene have different Bloch phases. -/
lemma blochPhase_honeycombDiracPoint_K_ne_K' (ha : a ≠ 0) :
    (honeycomb a).blochPhase (honeycombDiracPoint a .K) ≠
      (honeycomb a).blochPhase (honeycombDiracPoint a .K') := by
  rw [Ne, blochPhase_eq_blochPhase_iff,
    mem_reciprocalLattice_iff_of_basis _ (Pi.basisFun ℤ (Fin 2))]
  intro h
  obtain ⟨m, hm⟩ := h 0
  rw [vector_honeycomb_basisFun] at hm
  have hm' : (3 : ℝ) * m = 1 := by
    simp [PiLp.inner_apply, Fin.sum_univ_two] at hm
    field_simp at hm
    nlinarith [Real.pi_pos]
  have : (3 : ℤ) * m = 1 := by exact_mod_cast hm'
  omega

/-- The time-reversed Dirac point `-K` has the same Bloch phases as the Dirac point `K'`. -/
lemma blochPhase_neg_honeycombDiracPoint_K (ha : a ≠ 0) :
    (honeycomb a).blochPhase (-honeycombDiracPoint a .K) =
      (honeycomb a).blochPhase (honeycombDiracPoint a .K') := by
  rw [blochPhase_eq_blochPhase_iff, mem_reciprocalLattice_iff_of_basis _ (Pi.basisFun ℤ (Fin 2))]
  intro j
  refine ⟨-1, ?_⟩
  rw [vector_honeycomb_basisFun]
  fin_cases j <;> simp [PiLp.inner_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- The Dirac point `K` pairs with the first primitive translation of graphene, with
carbon-carbon distance `a`, to the phase angle `π + π/3`. -/
lemma inner_honeycombDiracPoint_K_vector_one_zero (ha : a ≠ 0) :
    inner ℝ (honeycombDiracPoint a .K) ((honeycomb a).vector ![1, 0]) = π + π / 3 := by
  rw [inner_vector_honeycomb_one_zero]
  simp only [Fin.isValue, honeycombDiracPoint_K, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp

/-- The Dirac point `K` pairs with the second primitive translation of graphene, with
carbon-carbon distance `a`, to the phase angle `π - π/3`. -/
lemma inner_honeycombDiracPoint_K_vector_zero_one (ha : a ≠ 0) :
    inner ℝ (honeycombDiracPoint a .K) ((honeycomb a).vector ![0, 1]) = π - π / 3 := by
  rw [inner_vector_honeycomb_zero_one]
  simp only [Fin.isValue, honeycombDiracPoint_K, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  field_simp

open Complex in
/-- With carbon-carbon distance `a`, the Bloch phase of the Dirac point `K` for the first
primitive translation is `-1/2 - (√3/2) I`. -/
lemma coe_blochPhase_honeycombDiracPoint_K_apply_one_zero (ha : a ≠ 0) :
    ((honeycomb a).blochPhase (honeycombDiracPoint a .K) ![1, 0] : ℂ) =
      -1 / 2 - (√3 / 2 : ℝ) * I := by
  have hc : Real.cos (π + π / 3) = -1 / 2 := by
    rw [Real.cos_add, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hs : Real.sin (π + π / 3) = -(√3 / 2) := by
    rw [Real.sin_add, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
    ring
  rw [coe_blochPhase_apply, inner_honeycombDiracPoint_K_vector_one_zero ha, mul_comm I,
    exp_ofReal_mul_I, hc, hs]
  push_cast
  ring

open Complex in
/-- With carbon-carbon distance `a`, the Bloch phase of the Dirac point `K` for the second
primitive translation is `-1/2 + (√3/2) I`. -/
lemma coe_blochPhase_honeycombDiracPoint_K_apply_zero_one (ha : a ≠ 0) :
    ((honeycomb a).blochPhase (honeycombDiracPoint a .K) ![0, 1] : ℂ) =
      -1 / 2 + (√3 / 2 : ℝ) * I := by
  have hc : Real.cos (π - π / 3) = -1 / 2 := by
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi, Real.cos_pi_div_three]
    ring
  have hs : Real.sin (π - π / 3) = √3 / 2 := by
    rw [Real.sin_sub, Real.cos_pi, Real.sin_pi, Real.sin_pi_div_three]
    ring
  rw [coe_blochPhase_apply, inner_honeycombDiracPoint_K_vector_zero_one ha, mul_comm I,
    exp_ofReal_mul_I, hc, hs]
  push_cast
  ring

/-- The three nearest-neighbour cell phases cancel at the valley centre `K` for
carbon-carbon distance `a`. -/
lemma one_add_blochPhase_honeycombDiracPoint_K_add_eq_zero (ha : a ≠ 0) :
    1 + ((honeycomb a).blochPhase (honeycombDiracPoint a .K) ![1, 0] : ℂ) +
      (honeycomb a).blochPhase (honeycombDiracPoint a .K) ![0, 1] = 0 := by
  rw [coe_blochPhase_honeycombDiracPoint_K_apply_one_zero ha,
    coe_blochPhase_honeycombDiracPoint_K_apply_zero_one ha]
  ring

/-! ## C. The Dirac points in the first Brillouin zone -/

/-- The Dirac points of graphene lie in its first Brillouin zone. -/
lemma honeycombDiracPoint_mem_firstBrillouinZone (ha : a ≠ 0) (v : HoneycombValley) :
    honeycombDiracPoint a v ∈ (honeycomb a).firstBrillouinZone := by
  rw [mem_firstBrillouinZone_iff_inner_le]
  intro g hg
  obtain ⟨m, rfl⟩ := (mem_reciprocalLattice_honeycomb_iff ha).1 hg
  rw [sum_zsmul_honeycombReciprocalVector]
  have key : ∀ p q : ℤ, p ≤ p ^ 2 - p * q + q ^ 2 := by
    intro p q
    rcases eq_or_ne q 0 with rfl | hq
    · nlinarith [Int.le_self_sq p, sq_nonneg (p - 1)]
    · have : 1 ≤ q ^ 2 := by nlinarith [Int.one_le_abs hq, sq_abs q]
      nlinarith [sq_nonneg (p - q), sq_nonneg (p - 1)]
  have h₀ : (m 0 : ℝ) ≤ m 0 ^ 2 - m 0 * m 1 + m 1 ^ 2 := by exact_mod_cast key (m 0) (m 1)
  have h₁ : (m 1 : ℝ) ≤ m 1 ^ 2 - m 1 * m 0 + m 0 ^ 2 := by exact_mod_cast key (m 1) (m 0)
  have h₀' := mul_le_mul_of_nonneg_left h₀ (sq_nonneg a⁻¹)
  have h₁' := mul_le_mul_of_nonneg_left h₁ (sq_nonneg a⁻¹)
  rw [← real_inner_self_eq_norm_sq, ← sub_nonneg, PiLp.inner_apply, PiLp.inner_apply]
  cases v <;> simp [Fin.sum_univ_two] <;> field_simp <;> ring_nf <;>
    rw [Real.sq_sqrt (by norm_num)] <;> linarith

/-- With the carbon-carbon distance `a`, both Dirac points of graphene are at the distance
`4π/(3√3a)` from the centre of the first Brillouin zone. -/
lemma norm_honeycombDiracPoint (ha : 0 < a) (v : HoneycombValley) :
    ‖honeycombDiracPoint a v‖ = 4 * π / (3 * √3 * a) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  cases v <;> simp [Fin.sum_univ_two] <;> field_simp <;> ring_nf <;> simp <;> ring

/-- Both Dirac points of graphene are as far from the reciprocal lattice vector `b₁ + b₂` as from
the origin. -/
lemma norm_honeycombDiracPoint_sub_sum_honeycombReciprocalVector_eq_norm (v : HoneycombValley) :
    ‖honeycombDiracPoint a v - ∑ i, honeycombReciprocalVector a i‖ = ‖honeycombDiracPoint a v‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  cases v <;> simp [Fin.sum_univ_two]

/-- The Dirac point `K` is as far from the reciprocal primitive vector `b₁` as from the origin. -/
lemma norm_honeycombDiracPoint_K_sub_honeycombReciprocalVector_zero_eq_norm :
    ‖honeycombDiracPoint a .K - honeycombReciprocalVector a 0‖ = ‖honeycombDiracPoint a .K‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  field_simp
  ring_nf
  rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]
  ring

/-- The Dirac point `K'` is as far from the reciprocal primitive vector `b₂` as from the origin. -/
lemma norm_honeycombDiracPoint_K'_sub_honeycombReciprocalVector_one_eq_norm :
    ‖honeycombDiracPoint a .K' - honeycombReciprocalVector a 1‖ = ‖honeycombDiracPoint a .K'‖ := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq, PiLp.inner_apply, PiLp.inner_apply]
  simp [Fin.sum_univ_two]
  field_simp
  ring_nf
  rw [show √3 ^ 4 = (√3 ^ 2) ^ 2 by ring, h3]
  ring

end Embedding

end Physlib.CondensedMatter.Crystal
