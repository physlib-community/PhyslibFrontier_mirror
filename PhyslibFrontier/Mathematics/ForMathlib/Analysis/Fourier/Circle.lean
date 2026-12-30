/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import PhyslibFrontier.Mathematics.ForMathlib.MeasureTheory.Function.AEEqOfIntegral
/-!

# Integrable functions on the circle determined by separating families of characters

## i. Overview

View the unit circle as a subset of `ℂ`, identified with the real plane. Let `I` be the imaginary
unit. Take a real `r` and a complex `z`. The character `w ↦ exp(r Re(conj w * z) I)` of the
additive group `ℂ` restricts to the function `u ↦ exp(r Re(u⁻¹ z) I)` on the circle, since
`conj u = u⁻¹` there. For a fixed nonzero `r`, these restrictions separate the points of the
circle. Their span is a star subalgebra of the continuous functions, since the product of the
restrictions for `z` and `z'` is the restriction for `z + z'`. By the Stone–Weierstrass theorem
this span is dense. So an integrable function whose products with all of them integrate to zero is
zero almost everywhere. The same argument applies to the integer powers on the circle for any
measure.

## ii. Key results

- `Circle.ae_eq_zero_of_forall_integral_zpow_mul_eq_zero` : uniqueness for integer powers.
- `Circle.exists_exp_ne_exp` : for `r ≠ 0` the restricted characters separate points.
- `Circle.ae_eq_zero_of_forall_integral_exp_mul_eq_zero` : an integrable function orthogonal to
  all restricted characters of one nonzero `r` is zero almost everywhere.

## iii. Table of contents

- A. Separating points
- B. Integrable functions orthogonal to all restricted characters

## iv. References

* Wikipedia, Stone–Weierstrass theorem, section Stone–Weierstrass theorem, complex version.
  <https://en.wikipedia.org/wiki/Stone%E2%80%93Weierstrass_theorem#Stone%E2%80%93Weierstrass_theorem,_complex_version>.
  [ref: wikipedia_stone_weierstrass_theorem]

-/

@[expose] public noncomputable section

namespace Circle

open MeasureTheory Complex

open scoped Pointwise

/-!

## A. Separating points

-/

lemma ae_eq_zero_of_forall_integral_mul_eq_zero {G : Type*} [AddGroup G]
    (e : G → C(Circle, ℂ)) (he_zero : e 0 = 1)
    (he_add : ∀ z w, e (z + w) = e z * e w) (he_star : ∀ z, star (e z) = e (-z))
    (hsepPoint : ∀ u v : Circle, u ≠ v → ∃ z, e z u ≠ e z v)
    {ν : Measure Circle} {φ : Circle → ℂ} (hφ : Integrable φ ν)
    (h : ∀ z, ∫ u, e z u * φ u ∂ν = 0) : φ =ᵐ[ν] 0 := by
  have hstar : star (Set.range e) ⊆ Set.range e := by
    rintro x ⟨z, hz⟩
    exact ⟨-z, by rw [← he_star, hz, star_star]⟩
  let A : StarSubalgebra ℂ C(Circle, ℂ) := StarAlgebra.adjoin ℂ (Set.range e)
  have hA : Subalgebra.toSubmodule A.toSubalgebra = Submodule.span ℂ (Set.range e) := by
    rw [StarAlgebra.adjoin_toSubalgebra, Set.union_eq_self_of_subset_right hstar]
    refine Algebra.adjoin_eq_span_of_subset ℂ (Set.Subset.trans ?_ Submodule.subset_span)
    intro x hx
    refine Submonoid.closure_induction (fun _ => id) ⟨0, he_zero⟩ ?_ hx
    rintro - - - - ⟨z, rfl⟩ ⟨w, rfl⟩
    exact ⟨z + w, he_add z w⟩
  have hsep : A.SeparatesPoints := by
    intro u v huv
    obtain ⟨z, hz⟩ := hsepPoint u v huv
    exact ⟨_, ⟨e z, StarAlgebra.subset_adjoin ℂ _ ⟨z, rfl⟩, rfl⟩, hz⟩
  have hclosure := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep
  let Φ : C(Circle, ℂ) → ℂ := fun g => ∫ u, g u * φ u ∂ν
  have hΦ : Continuous Φ := by
    refine (LipschitzWith.of_dist_le_mul fun g g' => ?_ :
      LipschitzWith (∫ u, ‖φ u‖ ∂ν).toNNReal Φ).continuous
    rw [dist_eq_norm, ← integral_sub (hφ.bdd_mul (g.continuous.aestronglyMeasurable)
      (ae_of_all _ fun u => g.norm_coe_le_norm u))
      (hφ.bdd_mul (g'.continuous.aestronglyMeasurable)
      (ae_of_all _ fun u => g'.norm_coe_le_norm u)),
      Real.coe_toNNReal _ (integral_nonneg fun _ => norm_nonneg _), mul_comm,
      ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hφ.norm.const_mul _) (ae_of_all _ fun u => ?_)
    rw [← sub_mul, norm_mul, dist_eq_norm]
    exact mul_le_mul_of_nonneg_right ((g - g').norm_coe_le_norm u) (norm_nonneg (φ u))
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range e), Φ g = 0 := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨z, rfl⟩ := hg
      exact h z
    | zero => simp [Φ]
    | add g g' _ _ hg hg' =>
      simp only [Φ, add_apply, add_mul] at hg hg' ⊢
      rw [integral_add (hφ.bdd_mul (g.continuous.aestronglyMeasurable)
        (ae_of_all _ fun u => g.norm_coe_le_norm u))
        (hφ.bdd_mul (g'.continuous.aestronglyMeasurable)
        (ae_of_all _ fun u => g'.norm_coe_le_norm u)), hg, hg', add_zero]
    | smul a g _ hg =>
      simp only [Φ, smul_apply, smul_eq_mul, mul_assoc] at hg ⊢
      rw [integral_const_mul, hg, mul_zero]
  have hall : ∀ g : C(Circle, ℂ), Φ g = 0 := by
    intro g
    have hg : g ∈ closure (A : Set C(Circle, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, hclosure]
      trivial
    refine closure_minimal (fun g hg => hspan g ?_) (isClosed_eq hΦ continuous_const) hg
    rw [← hA]
    exact hg
  refine hφ.ae_eq_zero_of_forall_integral_smul_eq_zero fun g => ?_
  have := hall ⟨fun u => ((g u : ℝ) : ℂ), by fun_prop⟩
  simpa only [Φ, ContinuousMap.coe_mk, ← Complex.real_smul] using this

/-- For a nonzero `r`, the restrictions to the circle of the characters
`u ↦ exp(r Re(u⁻¹ z) I)` separate the points of the circle. -/
lemma exists_exp_ne_exp {r : ℝ} (hr : r ≠ 0) {u v : Circle} (huv : u ≠ v) :
    ∃ z : ℂ, Complex.exp ((r * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) * I) ≠
      Complex.exp ((r * (((v⁻¹ : Circle) : ℂ) * z).re : ℝ) * I) := by
  set a : ℂ := ((u⁻¹ : Circle) : ℂ)
  set b : ℂ := ((v⁻¹ : Circle) : ℂ)
  have hd : a - b ≠ 0 := sub_ne_zero.2 fun h => huv (inv_injective (Circle.coe_inj.1 h))
  refine ⟨((Real.pi / r : ℝ) : ℂ) / (a - b), fun h => ?_⟩
  have hre : r * (a * (((Real.pi / r : ℝ) : ℂ) / (a - b))).re =
      r * (b * (((Real.pi / r : ℝ) : ℂ) / (a - b))).re + Real.pi := by
    have hsplit : a * (((Real.pi / r : ℝ) : ℂ) / (a - b)) =
        b * (((Real.pi / r : ℝ) : ℂ) / (a - b)) + ((Real.pi / r : ℝ) : ℂ) := by
      field_simp
      ring
    rw [hsplit, add_re, ofReal_re]
    field_simp
  rw [hre, ofReal_add, add_mul, Complex.exp_add, exp_pi_mul_I, mul_neg_one] at h
  exact Complex.exp_ne_zero _ (by linear_combination -h / 2)

/-!

## B. Integrable functions orthogonal to all restricted characters

-/

/-- For a nonzero `r`, an integrable function on the circle whose products with all the
restricted characters `u ↦ exp(r Re(u⁻¹ z) I)` integrate to zero is zero almost everywhere. -/
lemma ae_eq_zero_of_forall_integral_exp_mul_eq_zero {ν : Measure Circle} {r : ℝ} (hr : r ≠ 0)
    {φ : Circle → ℂ} (hφ : Integrable φ ν)
    (h : ∀ z : ℂ, ∫ u, Complex.exp ((r * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) * I) * φ u ∂ν = 0) :
    φ =ᵐ[ν] 0 := by
  let e : ℂ → C(Circle, ℂ) := fun z =>
    ⟨fun u => Complex.exp ((r * (((u⁻¹ : Circle) : ℂ) * z).re : ℝ) * I), by fun_prop⟩
  have he_zero : e 0 = 1 := by ext u; simp [e]
  have he_add (z w : ℂ) : e (z + w) = e z * e w := by
    ext u
    simp only [e, ContinuousMap.coe_mk, mul_apply, mul_add, add_re, mul_add,
      ofReal_add, add_mul, Complex.exp_add]
  have he_star (z : ℂ) : star (e z) = e (-z) := by
    ext u
    simp only [e, ContinuousMap.star_apply, ContinuousMap.coe_mk, mul_neg, neg_re, ofReal_neg,
      neg_mul, Complex.star_def, ← Complex.exp_conj, map_mul, conj_ofReal, conj_I]
  exact ae_eq_zero_of_forall_integral_mul_eq_zero e he_zero he_add he_star
    (fun _ _ => exists_exp_ne_exp hr) hφ h

/-- An integrable function on the circle is determined almost everywhere by its Fourier
coefficients for the given measure. -/
lemma ae_eq_zero_of_forall_integral_zpow_mul_eq_zero {ν : Measure Circle} {φ : Circle → ℂ}
    (hφ : Integrable φ ν) (h : ∀ k : ℤ, ∫ u, (u : ℂ) ^ k * φ u ∂ν = 0) : φ =ᵐ[ν] 0 := by
  let e : ℤ → C(Circle, ℂ) := fun k =>
    ⟨fun u => (u : ℂ) ^ k, by simp_rw [← Circle.coe_zpow]; fun_prop⟩
  refine ae_eq_zero_of_forall_integral_mul_eq_zero e ?_ ?_ ?_ ?_ hφ h
  · ext u; simp [e]
  · intro k l
    ext u
    exact zpow_add₀ (Circle.coe_ne_zero u) k l
  · intro k
    ext u
    simp only [e, ContinuousMap.star_apply, ContinuousMap.coe_mk, ← Circle.coe_zpow,
      Complex.star_def, ← Circle.coe_inv_eq_conj, zpow_neg]
  · intro u v huv
    exact ⟨1, by simpa [e, Circle.coe_inj] using huv⟩

end Circle
