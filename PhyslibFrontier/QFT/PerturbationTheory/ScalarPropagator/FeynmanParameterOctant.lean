/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PhyslibFrontier.QFT.PerturbationTheory.ScalarPropagator.Basic
/-!

# Feynman parameters with one weight fixed to one

## i. Overview

Feynman parametrisation combines a product of propagators into a power of a single propagator,
whose denominator is a weighted sum of the original denominators. The weights can be taken on
the simplex where they sum to one. Equivalently, one weight can be fixed to one, and the others
then run over all positive values. For four propagators the three free weights fill the
positive octant, which is the region of integration of this file.

## ii. Key results

- `FeynmanParametrisation.feynmanParameterOctant` is the region of the three free weights.
- `FeynmanParametrisation.prod_scalarPropagator_eq_integral_feynmanParameterOctant` combines
  four propagators.
- `FeynmanParametrisation.integral_feynmanParameterOctant_comp_mul` rescales the three free
  weights in an integral over the region.
- `FeynmanParametrisation.integral_feynmanParameterOctant_comp_swap_left` and
  `FeynmanParametrisation.integral_feynmanParameterOctant_comp_swap_right` exchange two of the
  three free weights in an integral over the region.

## iii. Table of contents

- A. The region of integration
- B. Combining four propagators
- C. Rescaling the Feynman parameters
- D. Exchanging the Feynman parameters

## iv. References

* Stefan Weinzierl, Feynman Integrals, section 2.5.3, equation (2.171), Feynman
  parametrisation on the simplex. <https://arxiv.org/pdf/2201.03593#page=47>.
  [ref: weinzierl_2022]
* Till Heckelbacher, Ivo Sachs, Evgeny Skvortsov, Pierre Vanhove, Analytical evaluation of
  AdS₄ Witten diagrams as flat space multi-loop Feynman integrals, section 4.1.1, equations
  (4.4) and (4.5), Feynman parameters as positive projective coordinates.
  <https://ar5iv.labs.arxiv.org/html/2201.09626#S4.SS1>.
  [ref: heckelbacher_sachs_skvortsov_vanhove_2022]

-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace FeynmanParametrisation

/-!

## A. The region of integration

-/

/-- The region of integration of the Feynman parameters of four propagators when the weight of
the first propagator is fixed to one. The three remaining weights are positive. -/
def feynmanParameterOctant : Set (ℝ × ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0

lemma feynmanParameterOctant_eq : feynmanParameterOctant = Ioi 0 ×ˢ Ioi 0 ×ˢ Ioi 0 := rfl

lemma mem_feynmanParameterOctant {a : ℝ × ℝ × ℝ} :
    a ∈ feynmanParameterOctant ↔ 0 < a.1 ∧ 0 < a.2.1 ∧ 0 < a.2.2 := by
  simp only [feynmanParameterOctant, mem_prod, mem_Ioi]

lemma measurableSet_feynmanParameterOctant : MeasurableSet feynmanParameterOctant :=
  measurableSet_Ioi.prod (measurableSet_Ioi.prod measurableSet_Ioi)

lemma isOpen_feynmanParameterOctant : IsOpen feynmanParameterOctant :=
  isOpen_Ioi.prod (isOpen_Ioi.prod isOpen_Ioi)

lemma volume_feynmanParameterOctant_pos : 0 < volume feynmanParameterOctant :=
  isOpen_feynmanParameterOctant.measure_pos volume
    ⟨(1, 1, 1), mem_feynmanParameterOctant.mpr ⟨one_pos, one_pos, one_pos⟩⟩

/-!

## B. Combining four propagators

-/

variable {D : Fin 4 → ℝ}

lemma six_mul_lintegral_feynmanParameterOctant_scalarPropagator_pow (hD : ∀ i, 0 < D i) :
    6 * ∫⁻ a in feynmanParameterOctant, ENNReal.ofReal
        (scalarPropagator (D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3) ^ 4) =
      ENNReal.ofReal (∏ i, scalarPropagator (D i)) := by
  have hm : Measurable fun a : ℝ × ℝ × ℝ => ENNReal.ofReal
      (scalarPropagator (D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3) ^ 4) := by
    fun_prop
  have h₁ : ∀ a₁ ∈ Ioi (0 : ℝ), 0 < D 0 + a₁ * D 1 := fun a₁ h₁ =>
    add_pos (hD 0) (mul_pos h₁ (hD 1))
  have h₂ : ∀ a₁ ∈ Ioi (0 : ℝ), ∀ a₂ ∈ Ioi (0 : ℝ), 0 < D 0 + a₁ * D 1 + a₂ * D 2 :=
    fun a₁ ha₁ a₂ ha₂ => add_pos (h₁ a₁ ha₁) (mul_pos ha₂ (hD 2))
  have hs : ∫⁻ a in feynmanParameterOctant, ENNReal.ofReal
        (scalarPropagator (D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3) ^ 4) =
      ∫⁻ a₁ in Ioi 0, ∫⁻ a₂ in Ioi 0, ∫⁻ a₃ in Ioi 0, ENNReal.ofReal
        (scalarPropagator (D 0 + a₁ * D 1 + a₂ * D 2 + a₃ * D 3) ^ 4) := by
    rw [feynmanParameterOctant, Measure.volume_eq_prod, Measure.volume_eq_prod,
      ← Measure.prod_restrict, ← Measure.prod_restrict, lintegral_prod _ hm.aemeasurable]
    exact lintegral_congr fun a₁ => lintegral_prod _
      (hm.comp measurable_prodMk_left).aemeasurable
  rw [hs, setLIntegral_congr_fun measurableSet_Ioi fun a₁ ha₁ =>
    (setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ =>
      lintegral_Ioi_scalarPropagator_add_mul_pow (hD 3) (h₂ a₁ ha₁ a₂ ha₂) 2).trans
    ((lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).trans (congrArg _
      (lintegral_Ioi_scalarPropagator_add_mul_pow (hD 2) (h₁ a₁ ha₁) 1))),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_Ioi_scalarPropagator_add_mul_pow (hD 1) (hD 0) 0]
  have hn : ∀ i, 0 ≤ scalarPropagator (D i) := fun i => scalarPropagator_nonneg (hD i).le
  have h0 := hn 0
  have h1 := hn 1
  have h2 := hn 2
  have h3 := hn 3
  rw [← ENNReal.ofReal_ofNat 6, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), Fin.prod_univ_four]
  congr 1
  push_cast
  ring

/-- The product of four scalar propagators with positive denominators is six times the
integral over positive Feynman parameters of the fourth power of the propagator whose
denominator is the sum of the four denominators weighted by the Feynman parameters, with the
weight of the first denominator fixed to one. -/
lemma prod_scalarPropagator_eq_integral_feynmanParameterOctant (hD : ∀ i, 0 < D i) :
    ∏ i, scalarPropagator (D i) = 6 * ∫ a in feynmanParameterOctant,
      scalarPropagator (D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3) ^ 4 := by
  have hn : 0 ≤ ∏ i, scalarPropagator (D i) :=
    Finset.prod_nonneg fun i _ => scalarPropagator_nonneg (hD i).le
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun a => Even.pow_nonneg (by decide) _)
      (by fun_prop : Measurable fun a : ℝ × ℝ × ℝ =>
        scalarPropagator (D 0 + a.1 * D 1 + a.2.1 * D 2 + a.2.2 * D 3) ^ 4).aestronglyMeasurable,
    ← ENNReal.toReal_ofNat 6, ← ENNReal.toReal_mul,
    six_mul_lintegral_feynmanParameterOctant_scalarPropagator_pow hD, ENNReal.toReal_ofReal hn]

/-!

## C. Rescaling the Feynman parameters

-/

/-- Rescaling each of the three free Feynman parameters by a positive constant divides an
integral over positive Feynman parameters by the product of the three constants, which are the
components of `c`. -/
lemma integral_feynmanParameterOctant_comp_mul (f : ℝ × ℝ × ℝ → ℝ) {c : ℝ × ℝ × ℝ}
    (hc : c ∈ feynmanParameterOctant) :
    ∫ t in feynmanParameterOctant, f (c.1 * t.1, c.2.1 * t.2.1, c.2.2 * t.2.2) =
      (c.1 * c.2.1 * c.2.2)⁻¹ * ∫ a in feynmanParameterOctant, f a := by
  obtain ⟨h1, h2, h3⟩ := mem_feynmanParameterOctant.mp hc
  have hI : ∀ {k : ℝ}, 0 < k → Measure.map (k * ·) (volume.restrict (Ioi (0 : ℝ))) =
      ENNReal.ofReal k⁻¹ • volume.restrict (Ioi (0 : ℝ)) := by
    intro k hk
    have hpre : (k * ·) ⁻¹' Ioi (0 : ℝ) = Ioi 0 := by
      ext x
      simp only [mem_preimage, mem_Ioi, mul_pos_iff_of_pos_left hk]
    rw [← abs_of_pos (inv_pos.mpr hk), ← Measure.restrict_smul, ← Real.map_volume_mul_left hk.ne',
      Measure.restrict_map (measurable_const_mul k) measurableSet_Ioi, hpre]
  have he : MeasurableEmbedding (Prod.map (c.1 * ·) (Prod.map (c.2.1 * ·) (c.2.2 * ·))) :=
    (measurableEmbedding_mulLeft₀ h1.ne').prodMap
      ((measurableEmbedding_mulLeft₀ h2.ne').prodMap (measurableEmbedding_mulLeft₀ h3.ne'))
  refine (he.integral_map f).symm.trans ?_
  rw [feynmanParameterOctant, Measure.volume_eq_prod, Measure.volume_eq_prod,
    ← Measure.prod_restrict, ← Measure.prod_restrict,
    ← Measure.map_prod_map _ _ (measurable_const_mul _)
      ((measurable_const_mul _).prodMap (measurable_const_mul _)),
    ← Measure.map_prod_map _ _ (measurable_const_mul _) (measurable_const_mul _), hI h1, hI h2,
    hI h3, Measure.prod_smul_left, Measure.prod_smul_right, Measure.prod_smul_left,
    Measure.prod_smul_right, Measure.prod_smul_right, smul_smul, smul_smul,
    integral_smul_measure, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_pos.mpr h1).le,
    ENNReal.toReal_ofReal (inv_pos.mpr h2).le, ENNReal.toReal_ofReal (inv_pos.mpr h3).le,
    smul_eq_mul, mul_inv, mul_inv, mul_right_comm c.1⁻¹]

/-!

## D. Exchanging the Feynman parameters

-/

/-- Exchanging the first two of the three free Feynman parameters does not change an integral
over positive Feynman parameters. -/
lemma integral_feynmanParameterOctant_comp_swap_left (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ t in feynmanParameterOctant, f (t.2.1, t.1, t.2.2) =
      ∫ a in feynmanParameterOctant, f a := by
  let e : ℝ × ℝ × ℝ ≃ᵐ ℝ × ℝ × ℝ := MeasurableEquiv.prodAssoc.symm.trans
    ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans MeasurableEquiv.prodAssoc)
  have h : MeasurePreserving e :=
    volume_preserving_prodAssoc.comp ((Measure.measurePreserving_swap.prod
      (MeasurePreserving.id volume)).comp volume_preserving_prodAssoc.symm)
  have hs : e ⁻¹' feynmanParameterOctant = feynmanParameterOctant := by
    ext t
    simp only [mem_preimage, mem_feynmanParameterOctant, e]
    exact and_left_comm
  have hi := h.setIntegral_preimage_emb e.measurableEmbedding f feynmanParameterOctant
  rwa [hs] at hi

/-- Exchanging the last two of the three free Feynman parameters does not change an integral
over positive Feynman parameters. -/
lemma integral_feynmanParameterOctant_comp_swap_right (f : ℝ × ℝ × ℝ → ℝ) :
    ∫ t in feynmanParameterOctant, f (t.1, t.2.2, t.2.1) =
      ∫ a in feynmanParameterOctant, f a := by
  have h : MeasurePreserving (Prod.map id Prod.swap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :=
    (MeasurePreserving.id volume).prod Measure.measurePreserving_swap
  have he : MeasurableEmbedding (Prod.map id Prod.swap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) :=
    MeasurableEmbedding.id.prodMap MeasurableEquiv.prodComm.measurableEmbedding
  have hs : (Prod.map id Prod.swap : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) ⁻¹' feynmanParameterOctant =
      feynmanParameterOctant := by
    ext t
    simp only [mem_preimage, mem_feynmanParameterOctant, Prod.map_fst, Prod.map_snd,
      Prod.fst_swap, Prod.snd_swap, id_eq, and_comm]
  have hi := h.setIntegral_preimage_emb he f feynmanParameterOctant
  rwa [hs] at hi

end FeynmanParametrisation
