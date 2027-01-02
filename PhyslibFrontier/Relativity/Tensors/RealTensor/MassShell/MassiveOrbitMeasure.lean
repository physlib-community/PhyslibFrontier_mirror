/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitEquiv
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.OpenPos
/-!
# Invariant measure on a future massive momentum orbit

## i. Overview

We integrate over the future massive orbit through the four-momentum `q` using spatial
Lebesgue measure divided by twice the time component. This component is the energy divided
by the speed of light. Under a restricted Lorentz transformation the spatial Jacobian
cancels the change in this density. This change of variables is proved for massive and massless
shells alike in `OnShellMomentum.lean`. `MasslessOrbitMeasure.lean` is the massless counterpart.

Integrals over the orbit are integrals over spatial momenta with the weight `1 / (2 p⁰)`. The
weight is positive, so the null sets are those of Lebesgue measure in spatial coordinates. This
turns integrals of plane waves at time zero into spatial Fourier transforms. Since the weight is
positive, every nonempty open set of four-momenta on the orbit has positive measure. Since it is
continuous, every four-momentum has a neighbourhood of finite measure. The four-momenta with time
component at most a real bound lie in a ball of spatial momenta, so they have finite measure too.
So a square-integrable wave function cut off at a bounded energy is integrable. The four-momentum
with zero spatial momentum is a single point of Lebesgue measure zero. So almost every four-momentum
of the orbit has nonzero spatial momentum, and the direction of motion is defined almost everywhere.

Parity and time reversal reverse the momentum of a particle. In spatial coordinates this is the
reflection `p ↦ -p`, which keeps Lebesgue measure and the weight. So momentum reversal keeps the
measure too.

## ii. Key results

- `massiveOrbitMeasure` : a nonzero, σ-finite measure on the orbit.
- `isOpenPosMeasure_massiveOrbitMeasure` : nonempty open sets have positive measure.
- `isLocallyFiniteMeasure_massiveOrbitMeasure` : every four-momentum has a neighbourhood of finite
  measure.
- `massiveOrbitMeasure_setOf_timeComponent_le_lt_top` : the four-momenta of bounded time component
  have finite measure.
- `smulInvariantMeasure_massiveOrbitMeasure` : Lorentz invariance by change of variables.
- `integral_massiveOrbitMeasure` : integrals over the orbit in spatial momentum coordinates.
- `ae_massiveOrbitMeasure_iff` : the null sets are those of Lebesgue measure in spatial
  coordinates.
- `ae_massiveOrbitMeasure_spatialPart_ne_zero` : almost every four-momentum of the orbit has
  nonzero spatial momentum.
- `measurePreserving_momentumReversal` : momentum reversal keeps the measure.

## iii. Table of contents

- A. The measure in spatial coordinates
- B. Lorentz invariance
- C. Integrals in spatial coordinates
- D. Momentum reversal

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, pp. 186–187 (the positive-energy massive momentum orbits and their
  Lorentz-invariant integration).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/186>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 2.3, eq. (2.40),
  invariant momentum integration. [ref: peskin_schroeder_qft]
-/

@[expose] public noncomputable section

namespace Lorentz.Vector

open LorentzGroup MeasureTheory

variable {q : Vector 3} (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

local notation "P" => EuclideanSpace ℝ (Fin 3)

/-!
## A. The measure in spatial coordinates
-/

/-- The Lorentz-invariant measure on the orbit of a future timelike four-momentum `q`.
In spatial momentum coordinates `p` it is Lebesgue measure divided by twice the time
component `√(‖p‖² + ⟪q, q⟫ₘ)`. -/
def massiveOrbitMeasure : Measure (MulAction.orbit (restricted 3) q) :=
  (volume.withDensity (fun p : P => ENNReal.ofReal (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))))).map
    (massiveOrbitEquiv hm ht)

lemma massiveOrbitMeasure_apply {s : Set (MulAction.orbit (restricted 3) q)}
    (hs : MeasurableSet s) :
    massiveOrbitMeasure hm ht s = ∫⁻ p in massiveOrbitEquiv hm ht ⁻¹' s,
      ENNReal.ofReal (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) := by
  rw [massiveOrbitMeasure, Measure.map_apply (massiveOrbitEquiv hm ht).measurable hs,
    withDensity_apply _ ((massiveOrbitEquiv hm ht).measurable hs)]

instance : SigmaFinite (massiveOrbitMeasure hm ht) := by
  rw [massiveOrbitMeasure]
  exact (massiveOrbitEquiv hm ht).sigmaFinite_map

lemma massiveOrbitMeasure_ne_zero : massiveOrbitMeasure hm ht ≠ 0 := by
  rw [massiveOrbitMeasure,
    Measure.map_ne_zero_iff (massiveOrbitEquiv hm ht).measurable.aemeasurable,
    Ne, withDensity_eq_zero_iff (by fun_prop)]
  intro h
  obtain ⟨p, hp⟩ := h.exists
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < 1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)))).ne' hp

instance : NeZero (massiveOrbitMeasure hm ht) := ⟨massiveOrbitMeasure_ne_zero hm ht⟩

/-- Every nonempty open set of four-momenta on the orbit has positive measure. The density
`1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))` in the spatial momentum `p` is positive everywhere. Here `q` is
the reference four-momentum of the orbit. -/
instance isOpenPosMeasure_massiveOrbitMeasure : (massiveOrbitMeasure hm ht).IsOpenPosMeasure := by
  have : (volume.withDensity fun p : P =>
      ENNReal.ofReal (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)))).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' (by fun_prop) (ae_of_all _ fun p =>
      (ENNReal.ofReal_pos.2 (by positivity)).ne')).isOpenPosMeasure
  exact (continuous_massiveOrbitEquiv hm ht).isOpenPosMeasure_map
    (massiveOrbitEquiv hm ht).surjective

/-- Every four-momentum on the orbit has a neighbourhood of finite measure, since the density of
the measure in spatial momentum coordinates is continuous. -/
instance isLocallyFiniteMeasure_massiveOrbitMeasure :
    IsLocallyFiniteMeasure (massiveOrbitMeasure hm ht) where
  finiteAtNhds k := by
    have hf : Continuous fun p : P => 1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)) := by
      have h : Continuous fun p : P => 2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := by fun_prop
      refine continuous_const.div h fun p => ?_
      have hp : 0 < 2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := by positivity
      exact hp.ne'
    obtain ⟨V, hV, hVf⟩ := (IsLocallyFiniteMeasure.withDensity_ofReal (μ := volume) hf).finiteAtNhds
      ((massiveOrbitEquiv hm ht).symm k)
    refine ⟨(massiveOrbitEquiv hm ht).symm ⁻¹' V,
      (continuous_massiveOrbitEquiv_symm hm ht).continuousAt.preimage_mem_nhds hV, ?_⟩
    rw [massiveOrbitMeasure, MeasurableEquiv.map_apply, ← Set.preimage_comp,
      MeasurableEquiv.symm_comp_self, Set.preimage_id]
    exact hVf

/-- The four-momenta of the orbit with time component at most the real bound `r` form a set of
finite measure. In spatial momentum coordinates they lie in the closed ball of radius `r`. -/
lemma massiveOrbitMeasure_setOf_timeComponent_le_lt_top (r : ℝ) :
    massiveOrbitMeasure hm ht {k | (k : Vector 3).timeComponent ≤ r} < ⊤ := by
  have hsub : {k : MulAction.orbit (restricted 3) q | (k : Vector 3).timeComponent ≤ r} ⊆
      massiveOrbitEquiv hm ht '' Metric.closedBall 0 r := by
    intro k (hk : (k : Vector 3).timeComponent ≤ r)
    refine ⟨(massiveOrbitEquiv hm ht).symm k, ?_, (massiveOrbitEquiv hm ht).apply_symm_apply k⟩
    have h := timeComponent_massiveOrbitEquiv hm ht ((massiveOrbitEquiv hm ht).symm k)
    rw [MeasurableEquiv.apply_symm_apply] at h
    rw [mem_closedBall_zero_iff, ← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt (le_add_of_nonneg_right hm.le)).trans (h ▸ hk)
  exact (measure_mono hsub).trans_lt
    ((isCompact_closedBall (0 : P) r).image (continuous_massiveOrbitEquiv hm ht)).measure_lt_top

/-!
## B. Lorentz invariance
-/

/-- The future massive orbit measure is invariant under restricted Lorentz transformations.
The spatial Jacobian cancels the change in the inverse energy weight. -/
instance smulInvariantMeasure_massiveOrbitMeasure :
    SMulInvariantMeasure (restricted 3) _ (massiveOrbitMeasure hm ht) where
  measure_preimage_smul Λ s hs := by
    let e := massiveOrbitEquiv hm ht
    have hmΛ := measurable_const_smul (α := MulAction.orbit (restricted 3) q) Λ
    have hF : (fun x => (Λ • onShellMomentum q x).spatialPart) =
        e.symm ∘ (fun k => Λ • k) ∘ e := rfl
    rw [massiveOrbitMeasure_apply hm ht (hmΛ hs), massiveOrbitMeasure_apply hm ht hs,
      ← setLIntegral_image_spatialPart_smul_onShellMomentum q Λ hm.le (e.measurable (hmΛ hs))
        (fun p _ => by positivity),
      hF, Set.image_comp, Set.image_comp, Set.image_preimage_eq _ e.surjective,
      Set.image_preimage_eq _ (MulAction.surjective Λ), MeasurableEquiv.image_eq_preimage_symm,
      MeasurableEquiv.symm_symm]

/-!
## C. Integrals in spatial coordinates
-/

/-- The density `1 / (2 √(‖p‖² + ⟪q, q⟫ₘ))` of the measure at the spatial momentum `p` is
nonnegative and finite. Here `q` is the reference four-momentum of the orbit. So converting the
density to an extended nonnegative real and back gives it again. -/
private lemma toReal_ofReal_one_div_two_mul_sqrt (p : P) :
    (ENNReal.ofReal (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)))).toReal = 1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ)) :=
  ENNReal.toReal_ofReal (by positivity)

/-- A property holds for almost every four-momentum on the orbit if and only if it holds at the
four-momenta of almost all spatial momenta `p`. The density of the measure is positive, so the
measure has the same null sets as Lebesgue measure in spatial coordinates. -/
lemma ae_massiveOrbitMeasure_iff {r : MulAction.orbit (restricted 3) q → Prop} :
    (∀ᵐ k ∂massiveOrbitMeasure hm ht, r k) ↔ ∀ᵐ p : P, r (massiveOrbitEquiv hm ht p) := by
  rw [massiveOrbitMeasure, (massiveOrbitEquiv hm ht).measurableEmbedding.ae_map_iff,
    ae_withDensity_iff (by fun_prop)]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
  exact ⟨fun h => h.mono fun p hp => hp (by positivity), fun h => h.mono fun p hp _ => hp⟩

/-- For the Lorentz-invariant measure on the orbit of a future timelike four-momentum, almost every
four-momentum has nonzero spatial momentum. -/
lemma ae_massiveOrbitMeasure_spatialPart_ne_zero :
    ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂massiveOrbitMeasure hm ht,
      (k : Vector 3).spatialPart ≠ 0 := by
  rw [ae_massiveOrbitMeasure_iff]
  exact Measure.ae_ne volume 0

/-- For the Lorentz-invariant measure on the orbit of a future timelike four-momentum, every wave
function vanishes at almost every four-momentum with zero spatial momentum. -/
lemma ae_massiveOrbitMeasure_apply_eq_zero_of_spatialPart_eq_zero {E : Type*} [Zero E]
    (f : MulAction.orbit (restricted 3) q → E) :
    ∀ᵐ (k : MulAction.orbit (restricted 3) q) ∂massiveOrbitMeasure hm ht,
      (k : Vector 3).spatialPart = 0 → f k = 0 :=
  (ae_massiveOrbitMeasure_spatialPart_ne_zero hm ht).mono fun _ hk h => absurd h hk

/-- A function `f` on the orbit is integrable if and only if, in the spatial momentum coordinates
`p`, the function `f` divided by twice the time component `√(‖p‖² + ⟪q, q⟫ₘ)` is integrable for
Lebesgue measure. Here `q` is the reference four-momentum of the orbit, and `⟪q, q⟫ₘ` is the
square of the product of the mass and the speed of light. -/
lemma integrable_massiveOrbitMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : MulAction.orbit (restricted 3) q → E} :
    Integrable f (massiveOrbitMeasure hm ht) ↔
      Integrable (fun p : P => (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) •
        f (massiveOrbitEquiv hm ht p)) := by
  rw [massiveOrbitMeasure, integrable_map_equiv, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [toReal_ofReal_one_div_two_mul_sqrt, Function.comp_apply]

/-- The integral of a function `f` over the orbit is the Lebesgue integral over spatial momenta
`p` of `f` divided by twice the time component `√(‖p‖² + ⟪q, q⟫ₘ)`. Here `q` is the reference
four-momentum of the orbit, and `⟪q, q⟫ₘ` is the square of the product of the mass and the speed
of light. This is the familiar `∫ d³p / (2 p⁰)`, with `p⁰` the time component. -/
lemma integral_massiveOrbitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : MulAction.orbit (restricted 3) q → E) :
    ∫ k, f k ∂massiveOrbitMeasure hm ht =
      ∫ p : P, (1 / (2 * √(‖p‖ ^ 2 + ⟪q, q⟫ₘ))) • f (massiveOrbitEquiv hm ht p) := by
  rw [massiveOrbitMeasure, integral_map_equiv, integral_withDensity_eq_integral_toReal_smul
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp only [toReal_ofReal_one_div_two_mul_sqrt]

/-!
## D. Momentum reversal
-/

/-- Reversing the momentum keeps the invariant measure on the orbit. -/
lemma measurePreserving_momentumReversal :
    MeasurePreserving (momentumReversal q) (massiveOrbitMeasure hm ht)
      (massiveOrbitMeasure hm ht) := by
  refine ⟨(momentumReversal q).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (momentumReversal q).measurable hs,
    massiveOrbitMeasure_apply hm ht ((momentumReversal q).measurable hs),
    massiveOrbitMeasure_apply hm ht hs]
  have h : massiveOrbitEquiv hm ht ⁻¹' (momentumReversal q ⁻¹' s) =
      Neg.neg ⁻¹' (massiveOrbitEquiv hm ht ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, massiveOrbitEquiv_neg]
  rw [h, ← (Measure.measurePreserving_neg (volume : Measure P)).setLIntegral_comp_preimage
    ((massiveOrbitEquiv hm ht).measurable hs) (by fun_prop)]
  simp only [norm_neg]

end Lorentz.Vector
