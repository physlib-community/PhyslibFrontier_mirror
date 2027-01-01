/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.DiracPoint
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
/-!

# Honeycomb structure factor

## i. Overview

The three nearest-neighbour hopping paths interfere through their relative Bloch phases.
The cell convention assigns unit phase to the bond inside the reference cell.
Using the actual bond vectors instead multiplies the structure factor by a common phase.
In graphene destructive interference is complete precisely at the two valley centres modulo
reciprocal lattice vectors.
Near the valley centre `K` the structure factor is linear in the displacement, up to a quadratic
error. With the carbon-carbon distance `a`, its magnitude is then `3a/2` times the length of the
displacement.

## ii. Key results

- `Crystal.Embedding.norm_honeycombStructureFactor_honeycomb_sq` : the cosine form of the
  squared magnitude in graphene.
- `Crystal.Embedding.honeycombStructureFactor_honeycomb_eq_zero_iff` : the two classes of zeros.
- `Crystal.Embedding.abs_norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le` : the
  magnitude near the valley centre `K` is `3a/2` times the displacement, up to a quadratic error.

## iii. Table of contents

- A. Cell phases
- B. Bond phases and planar dispersion
- C. Destructive interference
- D. Linearisation at the valley centre

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eqs. (1)–(6),
  <https://arxiv.org/pdf/0709.1163#page=4>. [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open scoped ComplexConjugate RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (R : Embedding Crystal.honeycomb E) (k : E)

/-! ## A. Cell phases -/

/-- The nearest-neighbour structure factor of the honeycomb lattice in the cell convention,
measured from an A site to its three B neighbours at wave vector `k`. -/
noncomputable def honeycombStructureFactor : ℂ :=
  1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1]

lemma honeycombStructureFactor_eq :
    R.honeycombStructureFactor k =
      1 + (R.blochPhase k ![1, 0] : ℂ) + R.blochPhase k ![0, 1] := rfl

/-- A reciprocal lattice shift leaves the cell structure factor unchanged. -/
lemma honeycombStructureFactor_add_of_mem_reciprocalLattice {g : E}
    (hg : g ∈ R.reciprocalLattice) :
    R.honeycombStructureFactor (k + g) = R.honeycombStructureFactor k := by
  rw [honeycombStructureFactor_eq, R.blochPhase_add_of_mem_reciprocalLattice k hg,
    honeycombStructureFactor_eq]

/-- Reversing the wave vector conjugates the honeycomb structure factor. -/
lemma honeycombStructureFactor_neg :
    R.honeycombStructureFactor (-k) = conj (R.honeycombStructureFactor k) := by
  simp only [honeycombStructureFactor_eq, blochPhase_neg, AddChar.inv_apply',
    Circle.coe_inv_eq_conj, map_add, map_one]

/-- At the zone centre all three honeycomb hopping paths interfere constructively. -/
@[simp] lemma honeycombStructureFactor_zero : R.honeycombStructureFactor 0 = 3 := by
  norm_num [honeycombStructureFactor_eq]

/-- The magnitude of the honeycomb structure factor never exceeds three. -/
lemma norm_honeycombStructureFactor_le : ‖R.honeycombStructureFactor k‖ ≤ 3 := by
  rw [honeycombStructureFactor_eq]
  refine (norm_add_le ..).trans ((add_le_add (norm_add_le ..) le_rfl).trans ?_)
  norm_num

/-! ## B. Bond phases and planar dispersion -/

variable (a : ℝ) (p : EuclideanSpace ℝ (Fin 2))

open Complex in
/-- With carbon-carbon distance `a`, the phase of the intracell bond converts the graphene
cell structure factor to the sum of the three bond phases. -/
lemma exp_mul_honeycombStructureFactor_honeycomb :
    exp (I * ⟪p, !₂[-a, 0]⟫) * (honeycomb a).honeycombStructureFactor p =
      exp (I * ⟪p, !₂[-a, 0]⟫) + exp (I * ⟪p, !₂[a / 2, √3 * a / 2]⟫) +
        exp (I * ⟪p, !₂[a / 2, -(√3 * a / 2)]⟫) := by
  rw [honeycombStructureFactor_eq, coe_blochPhase_apply, coe_blochPhase_apply,
    mul_add, mul_add, mul_one, ← exp_add, ← exp_add]
  simp [vector_honeycomb, PiLp.inner_apply, Fin.sum_univ_two]
  ring_nf

open Complex in
/-- With carbon-carbon distance `a`, the two intercell terms in the graphene structure
factor combine into a cosine times a common phase. -/
lemma honeycombStructureFactor_honeycomb_eq_cos :
    (honeycomb a).honeycombStructureFactor p = 1 +
      2 * (Real.cos (√3 * a * p 1 / 2) : ℂ) * exp ((3 * a * p 0 / 2 : ℝ) * I) := by
  let x := 3 * a * p 0 / 2
  let y := √3 * a * p 1 / 2
  have h₁ : ⟪p, (honeycomb a).vector ![1, 0]⟫ = x + y := by
    rw [inner_vector_honeycomb_one_zero]
    simp only [x, y]
    ring
  have h₂ : ⟪p, (honeycomb a).vector ![0, 1]⟫ = x - y := by
    rw [inner_vector_honeycomb_zero_one]
    simp only [x, y]
    ring
  rw [honeycombStructureFactor_eq, coe_blochPhase_apply, coe_blochPhase_apply, h₁, h₂,
    mul_comm I, mul_comm I, exp_ofReal_mul_I, exp_ofReal_mul_I, exp_ofReal_mul_I,
    Real.cos_add, Real.cos_sub, Real.sin_add, Real.sin_sub]
  simp only [x, y, ofReal_add, ofReal_sub, ofReal_mul]
  ring

/-- With carbon-carbon distance `a`, the squared magnitude of the graphene structure factor
is three plus the six next-nearest-neighbour phases paired into cosines. -/
lemma norm_honeycombStructureFactor_honeycomb_sq :
    ‖(honeycomb a).honeycombStructureFactor p‖ ^ 2 =
      3 + 2 * Real.cos (√3 * a * p 1) +
        4 * Real.cos (√3 * a * p 1 / 2) * Real.cos (3 * a * p 0 / 2) := by
  rw [honeycombStructureFactor_honeycomb_eq_cos, Complex.exp_ofReal_mul_I,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have h := Real.cos_two_mul (√3 * a * p 1 / 2)
  rw [mul_div_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] at h
  rw [h]
  linear_combination 4 * Real.cos (√3 * a * p 1 / 2) ^ 2 *
    Real.sin_sq_add_cos_sq (3 * a * p 0 / 2)

/-! ## C. Destructive interference -/

variable {k a}

/-- At a zero of the honeycomb structure factor the two primitive Bloch phases are inverses. -/
lemma blochPhase_eq_inv_of_honeycombStructureFactor_eq_zero
    (h : R.honeycombStructureFactor k = 0) :
    R.blochPhase k ![0, 1] = (R.blochPhase k ![1, 0])⁻¹ := by
  have hc := congrArg (conj : ℂ → ℂ) h
  rw [honeycombStructureFactor_eq] at h
  simp only [honeycombStructureFactor_eq, map_add, map_one, map_zero,
    ← Circle.coe_inv_eq_conj] at hc
  let x := R.blochPhase k ![1, 0]
  let y := R.blochPhase k ![0, 1]
  have hx : (x : ℂ) * ↑x⁻¹ = 1 := by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  have hy : (y : ℂ) * ↑y⁻¹ = 1 := by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
  apply eq_inv_of_mul_eq_one_right
  apply Circle.coe_inj.mp
  rw [Circle.coe_mul, Circle.coe_one]
  linear_combination (x : ℂ) * (y : ℂ) * hc - h - (y : ℂ) * hx - (x : ℂ) * hy

/-- Two zeros of the honeycomb structure factor with the same first primitive phase have
identical Bloch phases for every translation. -/
lemma blochPhase_eq_of_honeycombStructureFactor_eq_zero {q : E}
    (hk : R.honeycombStructureFactor k = 0) (hq : R.honeycombStructureFactor q = 0)
    (h : R.blochPhase k ![1, 0] = R.blochPhase q ![1, 0]) :
    R.blochPhase k = R.blochPhase q := by
  ext1 n
  have hn : n = n 0 • (![1, 0] : Fin 2 → ℤ) + n 1 • (![0, 1] : Fin 2 → ℤ) := by
    ext i
    fin_cases i <;> simp
  rw [hn, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul]
  simp only [AddChar.map_zsmul_eq_zpow,
    R.blochPhase_eq_inv_of_honeycombStructureFactor_eq_zero hk,
    R.blochPhase_eq_inv_of_honeycombStructureFactor_eq_zero hq, h]

/-- Up to wave vector reversal, all zeros of the honeycomb structure factor have the same
Bloch phases. -/
lemma blochPhase_eq_or_eq_neg_of_honeycombStructureFactor_eq_zero {q : E}
    (hk : R.honeycombStructureFactor k = 0) (hq : R.honeycombStructureFactor q = 0) :
    R.blochPhase k = R.blochPhase q ∨ R.blochPhase k = R.blochPhase (-q) := by
  have quad : ∀ {u : E}, R.honeycombStructureFactor u = 0 →
      (R.blochPhase u ![1, 0] : ℂ) ^ 2 + R.blochPhase u ![1, 0] + 1 = 0 := by
    intro u hu
    have hi := R.blochPhase_eq_inv_of_honeycombStructureFactor_eq_zero hu
    rw [honeycombStructureFactor_eq, hi] at hu
    let z := R.blochPhase u ![1, 0]
    have hz : (z : ℂ) * ↑z⁻¹ = 1 := by rw [← Circle.coe_mul, mul_inv_cancel, Circle.coe_one]
    linear_combination (z : ℂ) * hu - hz
  have h : ((R.blochPhase k ![1, 0] : ℂ) - R.blochPhase q ![1, 0]) *
      ((R.blochPhase k ![1, 0] : ℂ) - R.blochPhase q ![0, 1]) = 0 := by
    have hs := hq
    rw [honeycombStructureFactor_eq] at hs
    linear_combination quad hk - quad hq -
      ((R.blochPhase k ![1, 0] : ℂ) - R.blochPhase q ![1, 0]) * hs
  rcases mul_eq_zero.mp h with h | h
  · exact Or.inl (R.blochPhase_eq_of_honeycombStructureFactor_eq_zero hk hq
      (Circle.coe_inj.mp (sub_eq_zero.mp h)))
  · right
    apply R.blochPhase_eq_of_honeycombStructureFactor_eq_zero hk
    · rw [honeycombStructureFactor_neg, hq, map_zero]
    rw [blochPhase_neg, AddChar.inv_apply',
      ← R.blochPhase_eq_inv_of_honeycombStructureFactor_eq_zero hq]
    exact Circle.coe_inj.mp (sub_eq_zero.mp h)

/-- The graphene structure factor vanishes at either valley centre. -/
lemma honeycombStructureFactor_honeycombDiracPoint (ha : a ≠ 0) (v : HoneycombValley) :
    (honeycomb a).honeycombStructureFactor (honeycombDiracPoint a v) = 0 := by
  have h : (honeycomb a).honeycombStructureFactor (honeycombDiracPoint a .K) = 0 :=
    one_add_blochPhase_honeycombDiracPoint_K_add_eq_zero ha
  cases v
  · exact h
  rw [honeycombStructureFactor_eq, ← blochPhase_neg_honeycombDiracPoint_K ha,
    ← honeycombStructureFactor_eq, honeycombStructureFactor_neg, h, map_zero]

/-- The zeros of the graphene structure factor are precisely the reciprocal lattice translates
of the two Dirac points. -/
lemma honeycombStructureFactor_honeycomb_eq_zero_iff (ha : a ≠ 0) :
    (honeycomb a).honeycombStructureFactor p = 0 ↔
      ∃ v, p - honeycombDiracPoint a v ∈ (honeycomb a).reciprocalLattice := by
  simp only [← blochPhase_eq_blochPhase_iff]
  constructor
  · intro hp
    rcases (honeycomb a).blochPhase_eq_or_eq_neg_of_honeycombStructureFactor_eq_zero hp
      (honeycombStructureFactor_honeycombDiracPoint ha .K) with h | h
    · exact ⟨.K, h⟩
    · exact ⟨.K', h.trans (blochPhase_neg_honeycombDiracPoint_K ha)⟩
  · rintro ⟨v, hv⟩
    rw [honeycombStructureFactor_eq, hv, ← honeycombStructureFactor_eq,
      honeycombStructureFactor_honeycombDiracPoint ha]

/-! ## D. Linearisation at the valley centre -/

open Complex in
/-- With carbon-carbon distance `a`, the graphene structure factor at a displacement `q` from the
valley centre `K` is linear in `q` up to a quadratic error. -/
lemma norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le (ha : a ≠ 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    ‖(honeycomb a).honeycombStructureFactor (honeycombDiracPoint a .K + q) -
        (3 * a / 2 : ℝ) * ((q 1 : ℂ) - I * q 0)‖ ≤ 9 / 2 * a ^ 2 * ‖q‖ ^ 2 := by
  let φ₁ := a / 2 * (3 * q 0 + √3 * q 1)
  let φ₂ := a / 2 * (3 * q 0 - √3 * q 1)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hφ : φ₁ ^ 2 + φ₂ ^ 2 ≤ 9 / 2 * a ^ 2 * ‖q‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp only [Fin.sum_univ_two, φ₁, φ₂, RCLike.inner_apply, conj_trivial]
    nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg (q 0)),
      mul_nonneg (sq_nonneg a) (sq_nonneg (q 1))]
  have key : (honeycomb a).honeycombStructureFactor (honeycombDiracPoint a .K + q) -
        (3 * a / 2 : ℝ) * ((q 1 : ℂ) - I * q 0) =
      ((honeycomb a).blochPhase (honeycombDiracPoint a .K) ![1, 0] : ℂ) *
        (exp (I * φ₁) - 1 - I * φ₁) +
      ((honeycomb a).blochPhase (honeycombDiracPoint a .K) ![0, 1] : ℂ) *
        (exp (I * φ₂) - 1 - I * φ₂) := by
    rw [honeycombStructureFactor_eq, blochPhase_add, mul_apply, mul_apply, Circle.coe_mul,
      Circle.coe_mul, (honeycomb a).coe_blochPhase_apply q ![1, 0],
      (honeycomb a).coe_blochPhase_apply q ![0, 1], inner_vector_honeycomb_one_zero,
      inner_vector_honeycomb_zero_one, coe_blochPhase_honeycombDiracPoint_K_apply_one_zero ha,
      coe_blochPhase_honeycombDiracPoint_K_apply_zero_one ha]
    have h3' : ((√3 : ℝ) : ℂ) ^ 2 = 3 := by exact_mod_cast h3
    simp only [φ₁, φ₂]
    push_cast
    linear_combination (-((a : ℂ) * q 1 / 2) * I ^ 2) * h3' +
      (-(3 * (a : ℂ) * q 1 / 2)) * I_sq
  rw [key]
  refine (norm_add_le _ _).trans (le_trans ?_ hφ)
  rw [norm_mul, norm_mul, Circle.norm_coe, Circle.norm_coe, one_mul, one_mul]
  exact add_le_add (Complex.norm_exp_I_mul_ofReal_sub_one_sub_I_mul_ofReal_le φ₁)
    (Complex.norm_exp_I_mul_ofReal_sub_one_sub_I_mul_ofReal_le φ₂)

/-- With carbon-carbon distance `a`, the magnitude of the graphene structure factor at a
displacement `q` from the valley centre `K` is `3a/2` times the length of `q`, up to a quadratic
error. -/
lemma abs_norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le (ha : 0 < a)
    (q : EuclideanSpace ℝ (Fin 2)) :
    |‖(honeycomb a).honeycombStructureFactor (honeycombDiracPoint a .K + q)‖ -
        3 * a / 2 * ‖q‖| ≤ 9 / 2 * a ^ 2 * ‖q‖ ^ 2 := by
  have hL : ‖((3 * a / 2 : ℝ) : ℂ) * ((q 1 : ℂ) - Complex.I * q 0)‖ = 3 * a / 2 * ‖q‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    congr 1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.normSq_apply,
      ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    simp [Fin.sum_univ_two]
    ring
  rw [← hL]
  exact (abs_norm_sub_norm_le _ _).trans
    (norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le ha.ne' q)

end Physlib.CondensedMatter.Crystal.Embedding
