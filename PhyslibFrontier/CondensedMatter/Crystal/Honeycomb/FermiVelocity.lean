/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Honeycomb.EnergyBand
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.Sqrt
/-!

# The Dirac cone of graphene and its Fermi velocity

## i. Overview

Near each valley centre the two bands of nearest-neighbour graphene are cones.
The bands are `±v_F ‖q‖` at the small displacement `q` from the valley centre, up to a quadratic
error. The Fermi velocity is `v_F = 3a|t|/2` for the hopping energy `t` and the carbon-carbon
distance `a`, in units with `ħ = 1`.

With different energies on the two sublattices the cone acquires a gap. Then the band splitting
near either valley centre is that of a massive Dirac fermion, `√((V A - V B)² + 4 (v_F ‖q‖)²)`.
Here `V A - V B` is the difference of the sublattice energies. The splitting is `|V A - V B|` at the
valley centre.

## ii. Key results

- `Crystal.honeycombFermiVelocity` : the Fermi velocity `3a|t|/2` of graphene.
- `Crystal.TightBindingModel.abs_energyBand_honeycombTightBindingModel_zero_zero_sub_le` : the upper
  band is a cone near either valley centre.
- `Crystal.TightBindingModel.tendsto_energyBand_honeycombTightBindingModel_zero_zero_div_norm` :
  the slope of the upper band at either valley centre is the Fermi velocity.
- `Crystal.TightBindingModel.abs_energyBand_honeycombTightBindingModel_sub_sub_sqrt_le` : the band
  splitting is that of a massive Dirac fermion near either valley centre.

## iii. Table of contents

- A. The Fermi velocity
- B. The Dirac cone
- C. The gapped cone

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (7) (the linear dispersion near the Dirac point and
  the Fermi velocity `v_F = 3ta/2` for positive `t`), <https://arxiv.org/pdf/0709.1163#page=4>.
  [ref: castro_neto_graphene_2009]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

open HoneycombSublattice TightBindingModel Filter Topology

/-! ## A. The Fermi velocity -/

/-- The Fermi velocity `3a|t|/2` of graphene with nearest-neighbour hopping energy `t` and
carbon-carbon distance `a`, in units with `ħ = 1`. -/
noncomputable def honeycombFermiVelocity (a t : ℝ) : ℝ := 3 * a * |t| / 2

lemma honeycombFermiVelocity_eq (a t : ℝ) : honeycombFermiVelocity a t = 3 * a * |t| / 2 := rfl

/-- The Fermi velocity of graphene is nonnegative. -/
lemma honeycombFermiVelocity_nonneg {a : ℝ} (ha : 0 ≤ a) (t : ℝ) :
    0 ≤ honeycombFermiVelocity a t := by
  rw [honeycombFermiVelocity_eq]
  positivity

/-! ## B. The Dirac cone -/

variable {a : ℝ} (t : ℝ) (v : HoneycombValley) (q : EuclideanSpace ℝ (Fin 2))
  (V : honeycomb.UnitCell → ℝ)

/-- Near the valley centre `K` of graphene with carbon-carbon distance `a`, the magnitude of the
nearest-neighbour coupling between the sublattices is the Fermi velocity times the distance from
`K`, up to a quadratic error. -/
lemma abs_abs_mul_norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le (ha : 0 < a) :
    |(|t| * ‖(Embedding.honeycomb a).honeycombStructureFactor
        (Embedding.honeycombDiracPoint a .K + q)‖) - honeycombFermiVelocity a t * ‖q‖| ≤
      9 / 2 * |t| * a ^ 2 * ‖q‖ ^ 2 := by
  have h := Embedding.abs_norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le ha q
  rw [honeycombFermiVelocity_eq, show |t| * ‖(Embedding.honeycomb a).honeycombStructureFactor
      (Embedding.honeycombDiracPoint a .K + q)‖ - 3 * a * |t| / 2 * ‖q‖ =
      |t| * (‖(Embedding.honeycomb a).honeycombStructureFactor
        (Embedding.honeycombDiracPoint a .K + q)‖ - 3 * a / 2 * ‖q‖) by ring, abs_mul, abs_abs]
  calc _ ≤ |t| * (9 / 2 * a ^ 2 * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left h (abs_nonneg t)
    _ = _ := by ring

namespace TightBindingModel

/-- Near either valley centre of nearest-neighbour graphene with carbon-carbon distance `a`, the
upper band is the Fermi velocity times the distance from the valley centre, up to a quadratic
error. -/
lemma abs_energyBand_honeycombTightBindingModel_zero_zero_sub_le (ha : 0 < a) :
    |(honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 0 - honeycombFermiVelocity a t * ‖q‖| ≤
      9 / 2 * |t| * a ^ 2 * ‖q‖ ^ 2 := by
  obtain ⟨p, hp, he⟩ :=
    (honeycombTightBindingModel 0 t).exists_norm_eq_energyBand_honeycombDiracPoint_add_eq
      ha.ne' (conj_matrixElement_honeycombTightBindingModel 0 t) v q
  rw [he, energyBand_honeycombTightBindingModel_zero_zero, ← Embedding.honeycombStructureFactor_eq,
    ← hp]
  exact abs_abs_mul_norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le t p ha

/-- Near either valley centre of nearest-neighbour graphene with carbon-carbon distance `a`, the
lower band is minus the Fermi velocity times the distance from the valley centre, up to a
quadratic error. -/
lemma abs_energyBand_honeycombTightBindingModel_zero_one_add_le (ha : 0 < a) :
    |(honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 1 + honeycombFermiVelocity a t * ‖q‖| ≤
      9 / 2 * |t| * a ^ 2 * ‖q‖ ^ 2 := by
  have h := abs_energyBand_honeycombTightBindingModel_zero_zero_sub_le t v q ha
  rw [energyBand_honeycombTightBindingModel_zero_one,
    ← energyBand_honeycombTightBindingModel_zero_zero]
  rw [neg_add_eq_sub, abs_sub_comm]
  exact h

/-- The slope of the upper band of nearest-neighbour graphene at either valley centre, with
carbon-carbon distance `a`, is the Fermi velocity. -/
lemma tendsto_energyBand_honeycombTightBindingModel_zero_zero_div_norm (ha : 0 < a) :
    Tendsto (fun q : EuclideanSpace ℝ (Fin 2) =>
      (honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 0 / ‖q‖) (𝓝[≠] 0)
      (𝓝 (honeycombFermiVelocity a t)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun q => dist_nonneg) ?_ ?_ (g :=
    fun q : EuclideanSpace ℝ (Fin 2) => 9 / 2 * |t| * a ^ 2 * ‖q‖)
  · filter_upwards [self_mem_nhdsWithin] with q hq0
    have hn : 0 < ‖q‖ := norm_pos_iff.2 hq0
    have h := abs_energyBand_honeycombTightBindingModel_zero_zero_sub_le t v q ha
    have hd : (honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 0 / ‖q‖ - honeycombFermiVelocity a t =
        ((honeycombTightBindingModel 0 t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 0 - honeycombFermiVelocity a t * ‖q‖) / ‖q‖ := by
      field_simp
    rw [Real.dist_eq, hd, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc _ ≤ 9 / 2 * |t| * a ^ 2 * ‖q‖ ^ 2 := h
      _ = _ := by ring
  · have hc : Continuous fun q : EuclideanSpace ℝ (Fin 2) => 9 / 2 * |t| * a ^ 2 * ‖q‖ := by
      fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

/-! ## C. The gapped cone -/

/-- Near either valley centre of a nearest-neighbour honeycomb model with carbon-carbon distance
`a`, the band splitting is that of a massive Dirac fermion, up to a quadratic error. -/
lemma abs_energyBand_honeycombTightBindingModel_sub_sub_sqrt_le (ha : 0 < a) :
    |((honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 0 -
      (honeycombTightBindingModel V t).energyBand (Embedding.honeycomb a)
        (Embedding.honeycombDiracPoint a v + q) 1) -
      √((V A - V B) ^ 2 + 4 * (honeycombFermiVelocity a t * ‖q‖) ^ 2)| ≤
      9 * |t| * a ^ 2 * ‖q‖ ^ 2 := by
  obtain ⟨p, hp, he⟩ :=
    (honeycombTightBindingModel V t).exists_norm_eq_energyBand_honeycombDiracPoint_add_eq
      ha.ne' (conj_matrixElement_honeycombTightBindingModel V t) v q
  rw [he, energyBand_honeycombTightBindingModel_sub,
    blochHamiltonian_honeycombTightBindingModel_A_B, ← Embedding.honeycombStructureFactor_eq,
    ← hp]
  have hxy := abs_abs_mul_norm_honeycombStructureFactor_honeycombDiracPoint_K_add_sub_le t p ha
  set x := |t| * ‖(Embedding.honeycomb a).honeycombStructureFactor
    (Embedding.honeycombDiracPoint a .K + p)‖ with hx
  set y := honeycombFermiVelocity a t * ‖p‖ with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by
    rw [hy]
    exact mul_nonneg (honeycombFermiVelocity_nonneg ha.le t) (norm_nonneg _)
  have hnorm : ‖-(t : ℂ) * (Embedding.honeycomb a).honeycombStructureFactor
      (Embedding.honeycombDiracPoint a .K + p)‖ = x := by
    rw [hx, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have key : |√((V A - V B) ^ 2 + 4 * x ^ 2) - √((V A - V B) ^ 2 + 4 * y ^ 2)| ≤ 2 * |x - y| := by
    have h := Real.abs_sqrt_add_sq_sub_sqrt_add_sq_le (sq_nonneg (V A - V B)) (2 * x) (2 * y)
    rw [← mul_sub, abs_mul, abs_two] at h
    simpa only [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] using h
  calc _ ≤ 2 * |x - y| := key
    _ ≤ 2 * (9 / 2 * |t| * a ^ 2 * ‖p‖ ^ 2) := by linarith
    _ = _ := by ring

end TightBindingModel

end Physlib.CondensedMatter.Crystal
