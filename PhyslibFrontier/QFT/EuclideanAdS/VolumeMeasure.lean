/-
Copyright (c) 2027 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.EuclideanAdS.Basic
public import PhyslibFrontier.QFT.EuclideanAdS.Inversion
public import Mathlib.MeasureTheory.Function.Jacobian
public import PhyslibFrontier.Mathematics.ForMathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-!

# The volume measure of Euclidean anti-de Sitter space

## i. Overview

Euclidean anti-de Sitter space of dimension `d + 1` is covered by a radial coordinate `z > 0`
and a boundary position `x` in `d`-dimensional Euclidean space. Its metric
`ds² = (radius²/z²)(dz² + dx²)` gives the volume element `(radius/z)^(d+1) dz dx`, where
`radius` is the anti-de Sitter radius. Interaction vertices of Witten diagrams are integrated
over the bulk with this measure.

The translations, rotations and reflections of the boundary, the dilations that rescale `z`
and `x` together, and the inversion are isometries of anti-de Sitter space. They preserve the
volume measure.

The volume of anti-de Sitter space is infinite, both towards the boundary `z = 0` and towards
large `z`. A bulk integral therefore diverges unless its integrand falls off fast enough in both
regions.

## ii. Key results

- `EuclideanAdS.volumeMeasure` : the volume measure on points `(z, x)`.
- `EuclideanAdS.integral_volumeMeasure` : integrals against it as weighted flat integrals.
- `EuclideanAdS.measurePreserving_volumeMeasure_smul` : its invariance under dilations.
- `EuclideanAdS.measurePreserving_volumeMeasure_inversion` : its invariance under the inversion.
- `EuclideanAdS.lintegral_volumeMeasure_eq_top_of_forall_mem_Ioo_prod` : divergence of a bulk
  integral at the boundary.
- `EuclideanAdS.lintegral_volumeMeasure_eq_top_of_forall_norm_lt` : divergence of a bulk integral
  at large `z`.

## iii. Table of contents

- A. The volume measure
- B. Invariance under isometries
- C. Divergence of the volume

## iv. References

* D. Z. Freedman, S. D. Mathur, A. Matusis and L. Rastelli, Correlation functions in the
  CFT(d)/AdS(d+1) correspondence, section 2, equations (3), the metric, and (18), the measure of
  the bulk integral. <https://ar5iv.labs.arxiv.org/html/hep-th/9804058#S2>.
  [ref: freedman_mathur_matusis_rastelli_1999]

-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace EuclideanAdS

variable {d : ℕ} (A : EuclideanAdS d)

/-!

## A. The volume measure

-/

/-- The volume measure of Euclidean anti-de Sitter space in Poincaré coordinates. On the region
of positive radial coordinate `z` it is `(radius / z) ^ (d + 1)` times the flat measure, where
`radius` is the anti-de Sitter radius and `d` the dimension of the boundary. The rest of the
coordinate space has measure zero. The first component of a point is its radial coordinate and the
second is its boundary position. -/
def volumeMeasure : Measure (ℝ × Space d) :=
  (volume.restrict {p | 0 < p.1}).withDensity fun p =>
    ENNReal.ofReal ((A.radius / p.1) ^ (d + 1))

instance : SFinite A.volumeMeasure :=
  inferInstanceAs <| SFinite <| (volume.restrict {p : ℝ × Space d | 0 < p.1}).withDensity fun p =>
    ENNReal.ofReal ((A.radius / p.1) ^ (d + 1))

/-- Almost every point has positive radial coordinate with respect to the volume measure of
anti-de Sitter space. -/
lemma ae_volumeMeasure_pos : ∀ᵐ p ∂A.volumeMeasure, 0 < p.1 :=
  (withDensity_absolutelyContinuous _ _).ae_le
    (ae_restrict_mem (measurableSet_lt measurable_const measurable_fst))

/-- The integral of a field over anti-de Sitter space is its flat integral over the region of
positive radial coordinate, weighted by the volume element of the Poincaré metric. -/
lemma integral_volumeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × Space d → E) :
    ∫ p, f p ∂A.volumeMeasure =
      ∫ p in {p : ℝ × Space d | 0 < p.1}, (A.radius / p.1) ^ (d + 1) • f p := by
  rw [volumeMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun (measurableSet_lt measurable_const measurable_fst) fun p hp => ?_
  rw [ENNReal.toReal_ofReal (pow_nonneg (div_nonneg A.radius_pos.le (le_of_lt hp)) _)]

/-- The lower integral of a nonnegative field over anti-de Sitter space is its flat lower integral
over the region of positive radial coordinate, weighted by the volume element of the Poincaré
metric. -/
lemma lintegral_volumeMeasure {f : ℝ × Space d → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p, f p ∂A.volumeMeasure = ∫⁻ p in {p : ℝ × Space d | 0 < p.1},
      ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) * f p :=
  lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hf

/-!

## B. Invariance under isometries

-/

lemma measurePreserving_volumeMeasure_of_smul_map_volume (e : ℝ × Space d ≃ᵐ ℝ × Space d)
    (k : ℝ≥0∞) (hmap : k • Measure.map e volume = volume)
    (hpos : ∀ p, 0 < (e p).1 ↔ 0 < p.1)
    (hdens : ∀ p, ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) =
      k * ENNReal.ofReal ((A.radius / (e p).1) ^ (d + 1))) :
    MeasurePreserving e A.volumeMeasure A.volumeMeasure := by
  have hS : MeasurableSet {p : ℝ × Space d | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have hρ : Measurable fun p : ℝ × Space d => ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) := by
    fun_prop
  refine ⟨e.measurable, Measure.ext fun s hs => ?_⟩
  have hpre : e ⁻¹' (s ∩ {p | 0 < p.1}) = e ⁻¹' s ∩ {p | 0 < p.1} := by
    ext p
    simp [hpos]
  rw [e.map_apply, volumeMeasure, withDensity_apply _ (e.measurable hs), withDensity_apply _ hs,
    Measure.restrict_restrict (e.measurable hs), Measure.restrict_restrict hs, ← hpre,
    lintegral_congr fun p => hdens p]
  conv_rhs => rw [← hmap]
  rw [Measure.restrict_smul, lintegral_smul_measure, setLIntegral_map (hs.inter hS) hρ e.measurable,
    smul_eq_mul]
  exact lintegral_const_mul _ (hρ.comp e.measurable)

/-- The volume measure of anti-de Sitter space is invariant under translations of the
boundary. -/
lemma measurePreserving_volumeMeasure_add (a : Space d) :
    MeasurePreserving (fun p : ℝ × Space d => (p.1, p.2 + a)) A.volumeMeasure A.volumeMeasure := by
  refine A.measurePreserving_volumeMeasure_of_smul_map_volume
    ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.addRight a)) 1 ?_ (fun p => Iff.rfl)
    fun p => (one_mul _).symm
  rw [one_smul]
  exact ((MeasurePreserving.id volume).prod (measurePreserving_add_right volume a)).map_eq

/-- The volume measure of anti-de Sitter space is invariant under rotations and reflections of
the boundary. -/
lemma measurePreserving_volumeMeasure_linearIsometryEquiv (R : Space d ≃ₗᵢ[ℝ] Space d) :
    MeasurePreserving (fun p : ℝ × Space d => (p.1, R p.2)) A.volumeMeasure A.volumeMeasure := by
  refine A.measurePreserving_volumeMeasure_of_smul_map_volume
    ((MeasurableEquiv.refl ℝ).prodCongr R.toHomeomorph.toMeasurableEquiv) 1 ?_ (fun p => Iff.rfl)
    fun p => (one_mul _).symm
  rw [one_smul]
  exact ((MeasurePreserving.id volume).prod R.measurePreserving).map_eq

/-- The volume measure of anti-de Sitter space is invariant under dilations, which rescale the
radial coordinate and the boundary position by the same positive factor. -/
lemma measurePreserving_volumeMeasure_smul {c : ℝ} (hc : 0 < c) :
    MeasurePreserving (fun p : ℝ × Space d => c • p) A.volumeMeasure A.volumeMeasure := by
  refine A.measurePreserving_volumeMeasure_of_smul_map_volume (MeasurableEquiv.smul₀ c hc.ne')
    (ENNReal.ofReal (c ^ (d + 1))) ?_ (fun p => mul_pos_iff_of_pos_left hc) fun p => ?_
  · rw [MeasurableEquiv.coe_smul₀, Measure.volume_eq_prod, Measure.map_addHaar_smul _ hc.ne',
      Module.finrank_prod, Module.finrank_self, Space.finrank_eq_dim, add_comm 1 d,
      abs_of_pos (inv_pos.mpr (pow_pos hc _)), smul_smul, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (pow_pos hc _).ne', ENNReal.ofReal_one, one_smul]
  · rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, MeasurableEquiv.coe_smul₀, Prod.smul_fst,
      smul_eq_mul, mul_div_assoc', mul_div_mul_left _ _ hc.ne']

/-- The volume measure of anti-de Sitter space is invariant under the inversion in the unit
hemisphere centred at the origin of the boundary. -/
lemma measurePreserving_volumeMeasure_inversion :
    MeasurePreserving inversion A.volumeMeasure A.volumeMeasure := by
  have hS : MeasurableSet {p : ℝ × Space d | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  refine ⟨measurable_inversion, Measure.ext fun s hs => ?_⟩
  have hpre := (measurable_inversion hs).inter hS
  have himage : inversion '' (inversion ⁻¹' s ∩ {p | 0 < p.1}) =
      s ∩ {p : ℝ × Space d | 0 < p.1} := by
    rw [inversion_involutive.image_eq_preimage_symm]
    ext p
    simp
  rw [Measure.map_apply measurable_inversion hs, volumeMeasure,
    withDensity_apply _ (measurable_inversion hs), withDensity_apply _ hs,
    Measure.restrict_restrict (measurable_inversion hs), Measure.restrict_restrict hs, ← himage,
    Measure.volume_eq_prod, lintegral_image_eq_lintegral_abs_det_fderiv_mul _ hpre
      (fun p hp => (differentiableAt_inversion hp.2).hasFDerivAt.hasFDerivWithinAt)
      inversion_involutive.injective.injOn]
  refine setLIntegral_congr_fun hpre fun p hp => ?_
  have hz : 0 < p.1 := hp.2
  have hq : 0 < p.1 ^ 2 + ‖p.2‖ ^ 2 := by positivity
  rw [det_fderiv_inversion hz, abs_neg, abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← mul_pow, inversion_fst, div_div_eq_mul_div,
    ← mul_div_assoc, mul_comm A.radius, inv_mul_cancel_left₀ hq.ne']

/-- The integral of a field over anti-de Sitter space is unchanged when the field is evaluated at
the inverted point. -/
lemma integral_comp_inversion_volumeMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ × Space d → E) :
    ∫ p, f (inversion p) ∂A.volumeMeasure = ∫ p, f p ∂A.volumeMeasure :=
  A.measurePreserving_volumeMeasure_inversion.integral_comp measurableEmbedding_inversion f

/-!

## C. Divergence of the volume

-/

/-- The integral over anti-de Sitter space of a nonnegative field diverges at the boundary, when
the field near the boundary, over a set of boundary positions of positive volume, is at least a
positive constant times the radial coordinate to a power not more than the dimension `d` of the
boundary. -/
lemma lintegral_volumeMeasure_eq_top_of_forall_mem_Ioo_prod {f : ℝ × Space d → ℝ≥0∞}
    (hf : Measurable f) {s : Set (Space d)} (hs : MeasurableSet s) (hs0 : volume s ≠ 0)
    {C a : ℝ} (hC : 0 < C) (ha : a ≤ d)
    (h : ∀ p ∈ Set.Ioo (0 : ℝ) 1 ×ˢ s, ENNReal.ofReal (C * p.1 ^ a) ≤ f p) :
    ∫⁻ p, f p ∂A.volumeMeasure = ⊤ := by
  have hR := A.radius_pos
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
      = (∫⁻ z in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (z ^ (a - (d + 1 : ℕ)))) *
          ∫⁻ _ in s, ENNReal.ofReal (A.radius ^ (d + 1) * C) := by
        rw [Real.lintegral_ofReal_rpow_Ioo_eq_top one_pos (by push_cast; linarith),
          setLIntegral_const, ENNReal.top_mul]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne' hs0
    _ = ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ s, ENNReal.ofReal (p.1 ^ (a - (d + 1 : ℕ))) *
          ENNReal.ofReal (A.radius ^ (d + 1) * C) := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
        exact (lintegral_prod_mul (f := fun z : ℝ => ENNReal.ofReal (z ^ (a - (d + 1 : ℕ))))
          (g := fun _ => ENNReal.ofReal _) (by fun_prop) (by fun_prop)).symm
    _ ≤ ∫⁻ p in Set.Ioo (0 : ℝ) 1 ×ˢ s, ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) * f p := by
        refine setLIntegral_mono' (measurableSet_Ioo.prod hs) fun p hp => ?_
        have hz : 0 < p.1 := hp.1.1
        refine le_of_eq_of_le ?_ (mul_le_mul' le_rfl (h p hp))
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hz.le _), ← ENNReal.ofReal_mul (by positivity),
          Real.rpow_sub hz, Real.rpow_natCast]
        congr 1
        ring
    _ ≤ ∫⁻ p in {p : ℝ × Space d | 0 < p.1}, ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) * f p :=
        lintegral_mono_set fun p hp => hp.1.1
    _ = ∫⁻ p, f p ∂A.volumeMeasure := (A.lintegral_volumeMeasure hf).symm

/-- The integral over anti-de Sitter space of a nonnegative field diverges at large radial
coordinate, when the field there is at least a positive constant times the radial coordinate to a
power that is not negative. -/
lemma lintegral_volumeMeasure_eq_top_of_forall_norm_lt {f : ℝ × Space d → ℝ≥0∞}
    (hf : Measurable f) {C a M : ℝ} (hC : 0 < C) (ha : 0 ≤ a) (hM : 0 < M)
    (h : ∀ p : ℝ × Space d, M < p.1 → ‖p.2‖ < p.1 → ENNReal.ofReal (C * p.1 ^ a) ≤ f p) :
    ∫⁻ p, f p ∂A.volumeMeasure = ⊤ := by
  have hR := A.radius_pos
  have hS : MeasurableSet {p : ℝ × Space d | M < p.1 ∧ ‖p.2‖ < p.1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_snd.norm measurable_fst)
  refine top_unique ?_
  calc (⊤ : ℝ≥0∞)
      = ∫⁻ z in Set.Ioi M, ENNReal.ofReal (z ^ (a - 1)) *
          (ENNReal.ofReal (A.radius ^ (d + 1) * C) * volume (Metric.ball (0 : Space d) 1)) := by
        rw [lintegral_mul_const _ (by fun_prop),
          Real.lintegral_ofReal_rpow_Ioi_eq_top hM (by linarith), ENNReal.top_mul]
        exact mul_ne_zero (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          (Metric.measure_ball_pos volume _ one_pos).ne'
    _ = ∫⁻ z in Set.Ioi M, ∫⁻ _ in Metric.ball (0 : Space d) z,
          ENNReal.ofReal ((A.radius / z) ^ (d + 1)) * ENNReal.ofReal (C * z ^ a) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
        have hz0 : 0 < z := hM.trans hz
        rw [setLIntegral_const, Measure.addHaar_ball_of_pos volume 0 hz0, Space.finrank_eq_dim,
          ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          Real.rpow_sub_one hz0.ne', div_pow]
        congr 2
        field_simp
        ring
    _ = ∫⁻ p in {p : ℝ × Space d | M < p.1 ∧ ‖p.2‖ < p.1},
          ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) * ENNReal.ofReal (C * p.1 ^ a) := by
        rw [← lintegral_indicator hS, Measure.volume_eq_prod,
          lintegral_prod _ (Measurable.aemeasurable ((by fun_prop : Measurable _).indicator hS)),
          ← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun z => ?_
        by_cases hz : M < z
        · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hz),
            ← lintegral_indicator Metric.isOpen_ball.measurableSet]
          refine lintegral_congr fun x => ?_
          classical
          simp only [Set.indicator_apply, Set.mem_ofPred_eq, hz, true_and, mem_ball_zero_iff]
        · simp [hz]
    _ ≤ ∫⁻ p in {p : ℝ × Space d | M < p.1 ∧ ‖p.2‖ < p.1},
          ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) * f p :=
        setLIntegral_mono' hS fun p hp => mul_le_mul' le_rfl (h p hp.1 hp.2)
    _ ≤ ∫⁻ p in {p : ℝ × Space d | 0 < p.1}, ENNReal.ofReal ((A.radius / p.1) ^ (d + 1)) * f p :=
        lintegral_mono_set fun p hp => hM.trans hp.1
    _ = ∫⁻ p, f p ∂A.volumeMeasure := (A.lintegral_volumeMeasure hf).symm

end EuclideanAdS
