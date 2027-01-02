/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitEquiv
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
/-!
# Invariant measure on a future massless momentum orbit

## i. Overview

We integrate over the future massless orbit through the four-momentum `q`, for example the
momenta of a photon, using spatial Lebesgue measure divided by twice the length `‖p‖` of the
spatial momentum. This length is the energy divided by the speed of light. The spatial momentum
`0` is left out: it is not on the orbit, and it is a single point, so it carries no Lebesgue
measure. Under a restricted Lorentz transformation the spatial Jacobian cancels the change in the
density, as on the massive orbits (`MassiveOrbitMeasure.lean`).

This is the measure of the one-particle Hilbert space of a massless particle, such as the photon
of helicity `±1`.

The particles moving along the negative direction of an axis form a ray of spatial momenta. A ray
has no volume, so they carry no measure. The light-front boost `Lorentz.ISL2C.lightFrontBoost`
is continuous off the ray along the negative z axis. So it is continuous almost everywhere on the
orbit.

Integrals over the orbit are integrals over nonzero spatial momenta with the weight `1 / (2 ‖p‖)`.
The weight is positive there, so the null sets are those of Lebesgue measure in spatial
coordinates. This turns integrals of plane waves at time zero into spatial Fourier transforms, as
on the massive orbits. Every nonempty open set of four-momenta on the orbit has positive measure.
Every four-momentum has a neighbourhood of finite measure, since the weight `1 / (2 ‖p‖)` stays
bounded on a ball that avoids zero spatial momentum. This is what makes Lorentz transformations
act continuously on the states.

The weight `1 / (2 ‖p‖)` grows without bound near zero spatial momentum, but it stays integrable
there. Take a nonnegative real bound `r`. The four-momenta with time component at most `r` are
those whose spatial momentum is nonzero and has length at most `r`. Their measure is `π r²`. So
the four-momenta below any energy cut-off have finite measure. A square-integrable state cut off
at bounded energy is then integrable, and its field is smooth. The states whose fields are smooth
solutions of the wave equation are dense
(`Lorentz.ISL2C.dense_contDiff_and_dAlembertian_planeWaveIntegral_masslessOrbitMeasure_eq_zero`).

Parity reverses the momentum of a particle. In spatial coordinates this is the reflection
`p ↦ -p`, which keeps Lebesgue measure and the weight `1 / (2 ‖p‖)`. So momentum reversal keeps
the measure, as on the massive orbits. It exchanges the rays along the negative and the positive
direction of an axis, so the particles moving along the positive direction carry no measure
either.

## ii. Key results

- `masslessOrbitMeasure` : a nonzero, σ-finite measure on the orbit.
- `isOpenPosMeasure_masslessOrbitMeasure` : nonempty open sets have positive measure.
- `isLocallyFiniteMeasure_masslessOrbitMeasure` : every four-momentum has a neighbourhood of
  finite measure.
- `masslessOrbitMeasure_setOf_timeComponent_le` : the four-momenta with time component at most
  the nonnegative real bound `r` have measure `π r²`.
- `masslessOrbitMeasure_setOf_timeComponent_le_lt_top` : for every real bound `r`, the
  four-momenta with time component at most `r` have finite measure.
- `masslessOrbitMeasure_setOf_add_nonpos` : the particles moving along the negative direction of
  an axis carry no measure.
- `smulInvariantMeasure_masslessOrbitMeasure` : Lorentz invariance by change of variables.
- `integral_masslessOrbitMeasure` : integrals over the orbit in spatial momentum coordinates.
- `ae_masslessOrbitMeasure_iff` : the null sets are those of Lebesgue measure in spatial
  coordinates.
- `measurePreserving_momentumReversal_masslessOrbitMeasure` : momentum reversal keeps the
  measure.
- `ae_masslessOrbitMeasure_sub_pos` : the particles moving along the positive direction of an
  axis carry no measure either.

## iii. Table of contents

- A. The measure in spatial coordinates
- B. Lorentz invariance
- C. Integrals in spatial coordinates
- D. Momentum reversal

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, pp. 186–187 (the positive-energy massless momentum orbits and their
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

variable {q : Vector 3} (hm : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

local notation "P" => EuclideanSpace ℝ (Fin 3)

/-!
## A. The measure in spatial coordinates
-/

/-- The Lorentz-invariant measure on the orbit of a future null four-momentum `q`. In the
nonzero spatial momentum coordinates `p` it is Lebesgue measure divided by twice the length
`‖p‖`. -/
def masslessOrbitMeasure : Measure (MulAction.orbit (restricted 3) q) :=
  ((volume.withDensity (fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖)))).comap
    (Subtype.val : {p : P // p ≠ 0} → P)).map (masslessOrbitEquiv hm ht)

lemma masslessOrbitMeasure_apply {s : Set (MulAction.orbit (restricted 3) q)}
    (hs : MeasurableSet s) :
    masslessOrbitMeasure hm ht s = ∫⁻ p in Subtype.val '' (masslessOrbitEquiv hm ht ⁻¹' s),
      ENNReal.ofReal (1 / (2 * ‖p‖)) := by
  have he : MeasurableEmbedding (Subtype.val : {p : P // p ≠ 0} → P) :=
    .subtypeVal (measurableSet_singleton 0).compl
  rw [masslessOrbitMeasure, Measure.map_apply (masslessOrbitEquiv hm ht).measurable hs,
    he.comap_apply,
    withDensity_apply _ (he.measurableSet_image' ((masslessOrbitEquiv hm ht).measurable hs))]

instance : SigmaFinite (masslessOrbitMeasure hm ht) := by
  rw [masslessOrbitMeasure]
  exact (masslessOrbitEquiv hm ht).sigmaFinite_map

/-- The measure is not zero: the density is positive away from zero spatial momentum, and the
nonzero spatial momenta have infinite Lebesgue measure. -/
lemma masslessOrbitMeasure_ne_zero : masslessOrbitMeasure hm ht ≠ 0 := by
  intro h
  have hS : MeasurableSet {p : P | p ≠ 0} := (measurableSet_singleton 0).compl
  have hu := masslessOrbitMeasure_apply hm ht MeasurableSet.univ
  rw [h, Set.preimage_univ, Set.image_univ, Subtype.range_coe_subtype, FunLike.coe_zero,
    Pi.zero_apply, eq_comm, lintegral_eq_zero_iff (by fun_prop),
    Filter.EventuallyEq, ae_restrict_iff' hS, ae_iff] at hu
  have h0 : volume ({0}ᶜ : Set P) = 0 := by
    refine (congrArg volume (Set.ext fun p => ?_)).trans hu
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq, Pi.zero_apply,
      ENNReal.ofReal_eq_zero, not_imp, not_le]
    exact ⟨fun hp => ⟨hp, by positivity⟩, fun hp => hp.1⟩
  have hv := measure_univ_le_add_compl (μ := (volume : Measure P)) {0}
  rw [measure_singleton, h0, add_zero, nonpos_iff_eq_zero, Measure.measure_univ_eq_zero] at hv
  exact NeZero.ne (volume : Measure P) hv

instance : NeZero (masslessOrbitMeasure hm ht) := ⟨masslessOrbitMeasure_ne_zero hm ht⟩

/-- Every nonempty open set of four-momenta on the orbit has positive measure. The density
`1 / (2 * ‖p‖)` in the spatial momentum `p` is positive away from zero spatial momentum, a single
point of no volume. -/
instance isOpenPosMeasure_masslessOrbitMeasure :
    (masslessOrbitMeasure hm ht).IsOpenPosMeasure := by
  have : (volume.withDensity fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))).IsOpenPosMeasure :=
    (withDensity_absolutelyContinuous' (by fun_prop) ((Measure.ae_ne volume 0).mono fun p hp =>
      (ENNReal.ofReal_pos.2 (by positivity)).ne')).isOpenPosMeasure
  have : ((volume.withDensity fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))).comap
      (Subtype.val : {p : P // p ≠ 0} → P)).IsOpenPosMeasure :=
    Measure.IsOpenPosMeasure.comap _ isOpen_ne.isOpenEmbedding_subtypeVal
  exact (continuous_masslessOrbitEquiv hm ht).isOpenPosMeasure_map
    (masslessOrbitEquiv hm ht).surjective

/-- Every four-momentum of the orbit has a neighbourhood of finite measure, since the weight
`1 / (2 ‖p‖)` in the spatial momentum `p` is bounded near any nonzero spatial momentum. -/
instance isLocallyFiniteMeasure_masslessOrbitMeasure :
    IsLocallyFiniteMeasure (masslessOrbitMeasure hm ht) where
  finiteAtNhds k := by
    set p₀ := ((masslessOrbitEquiv hm ht).symm k).val
    have hp₀ : 0 < ‖p₀‖ := norm_pos_iff.2 ((masslessOrbitEquiv hm ht).symm k).2
    have hf : Continuous fun k => ((masslessOrbitEquiv hm ht).symm k).val :=
      continuous_subtypeVal.comp (continuous_masslessOrbitEquiv_symm hm ht)
    refine ⟨(fun k => ((masslessOrbitEquiv hm ht).symm k).val) ⁻¹' Metric.ball p₀ (‖p₀‖ / 2),
      hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity)), ?_⟩
    rw [masslessOrbitMeasure_apply hm ht (measurableSet_ball.preimage hf.measurable)]
    refine lt_of_le_of_lt (lintegral_mono_set (t := Metric.ball p₀ (‖p₀‖ / 2)) ?_) ?_
    · rintro _ ⟨p, hp, rfl⟩
      simpa using hp
    refine lt_of_le_of_lt (setLIntegral_mono measurable_const fun p hp => ?_)
      (lt_of_eq_of_lt (setLIntegral_const _ (ENNReal.ofReal (1 / ‖p₀‖)))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top))
    refine ENNReal.ofReal_le_ofReal (one_div_le_one_div_of_le hp₀ ?_)
    have h := norm_sub_norm_le p₀ p
    rw [Metric.mem_ball, dist_eq_norm, ← norm_neg, neg_sub] at hp
    linarith

/-- For a nonnegative real bound `r`, the four-momenta of the orbit with time component at most
`r` have measure `π r²`. -/
lemma masslessOrbitMeasure_setOf_timeComponent_le {r : ℝ} (hr : 0 ≤ r) :
    masslessOrbitMeasure hm ht {k | (k : Vector 3).timeComponent ≤ r} =
      ENNReal.ofReal (Real.pi * r ^ 2) := by
  have hS : Subtype.val '' (masslessOrbitEquiv hm ht ⁻¹'
      {k | (k : Vector 3).timeComponent ≤ r}) = Metric.closedBall (0 : P) r \ {0} := by
    ext p
    constructor
    · rintro ⟨p, hp, rfl⟩
      have h : (masslessOrbitEquiv hm ht p).val.timeComponent ≤ r := hp
      rw [timeComponent_masslessOrbitEquiv] at h
      exact ⟨mem_closedBall_zero_iff.2 h, p.2⟩
    · rintro ⟨hp, hp0⟩
      exact ⟨⟨p, hp0⟩, (timeComponent_masslessOrbitEquiv hm ht ⟨p, hp0⟩).trans_le
        (mem_closedBall_zero_iff.1 hp), rfl⟩
  have hf : IntegrableOn (fun p : P => 1 / (2 * ‖p‖)) (Metric.closedBall 0 r) := by
    refine (integrableOn_ball_of_norm_le_rpow (C := 1 / 2) (α := 1) (r := r + 1) (by simp)
      (by simp) (ae_of_all _ fun p => le_of_eq ?_)
      (Measurable.aestronglyMeasurable (by fun_prop))).mono_set
      (Metric.closedBall_subset_ball (by linarith))
    rw [Real.rpow_neg_one, Real.norm_of_nonneg (by positivity)]
    ring
  have hi : (Metric.closedBall (0 : P) r).indicator (fun p : P => 1 / (2 * ‖p‖)) =
      fun p => (Set.Iic r).indicator (fun y : ℝ => 1 / (2 * y)) ‖p‖ := by
    funext p
    simp [Set.indicator]
  rw [masslessOrbitMeasure_apply hm ht (measurableSet_timeComponent_le r), hS,
    setLIntegral_congr (sdiff_null_ae_eq_self (measure_singleton 0)),
    ← ofReal_integral_eq_lintegral_ofReal hf (ae_of_all _ fun p => by positivity),
    ← integral_indicator measurableSet_closedBall, hi,
    integral_fun_norm_addHaar volume (fun y => (Set.Iic r).indicator (fun y : ℝ => 1 / (2 * y)) y),
    setIntegral_congr_fun measurableSet_Ioi (g := (Set.Iic r).indicator (fun y : ℝ => y / 2))
      fun y (hy : 0 < y) => ?_]
  · rw [setIntegral_indicator measurableSet_Iic, Set.Ioi_inter_Iic,
      ← intervalIntegral.integral_of_le hr, intervalIntegral.integral_div, integral_id,
      measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, finrank_euclideanSpace_fin, nsmul_eq_mul,
      smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ Real.pi * 4 / 3)]
    congr 1
    ring
  · by_cases h : y ≤ r
    · simp [Set.indicator, h]
      field_simp
    · simp [Set.indicator, h]

/-- The four-momenta of the orbit with time component at most the real bound `r` form a set of
finite measure. The time component is the energy divided by the speed of light. -/
lemma masslessOrbitMeasure_setOf_timeComponent_le_lt_top (r : ℝ) :
    masslessOrbitMeasure hm ht {k | (k : Vector 3).timeComponent ≤ r} < ⊤ := by
  refine (measure_mono fun k hk => ?_).trans_lt
    ((masslessOrbitMeasure_setOf_timeComponent_le hm ht (le_max_right r 0)).trans_lt
      ENNReal.ofReal_lt_top)
  exact le_trans hk (le_max_left r 0)

/-- The particles moving along the negative direction of the axis `i` carry no measure. Here
`k (Sum.inl 0)` is the time component of a four-momentum `k` of the orbit and `k (Sum.inr i)` its
component along that axis. Their sum is positive except on this ray. A ray of spatial momenta
has no volume. So a choice of standard Lorentz transformations that is continuous off such a ray,
like the light-front boost for the z axis, is continuous almost everywhere. -/
lemma masslessOrbitMeasure_setOf_add_nonpos (i : Fin 3) :
    masslessOrbitMeasure hm ht
      {k | (k : Vector 3) (Sum.inl 0) + (k : Vector 3) (Sum.inr i) ≤ 0} = 0 := by
  have hcoord (μ : Fin 1 ⊕ Fin 3) :
      Measurable fun k : MulAction.orbit (restricted 3) q => (k : Vector 3) μ :=
    (coordCLM μ).continuous.measurable.comp measurable_subtypeVal
  have hS : MeasurableSet {k : MulAction.orbit (restricted 3) q |
      (k : Vector 3) (Sum.inl 0) + (k : Vector 3) (Sum.inr i) ≤ 0} :=
    measurableSet_le ((hcoord _).add (hcoord _)) measurable_const
  rw [masslessOrbitMeasure_apply hm ht hS]
  refine setLIntegral_measure_zero _ _ (measure_mono_null ?_ (Measure.addHaar_submodule volume
    (LinearMap.ker (EuclideanSpace.projₗ (i + 1) : P →ₗ[ℝ] ℝ)) fun h => ?_))
  · rintro _ ⟨k, hk, rfl⟩
    have hK : (masslessOrbitEquiv hm ht k).val ∈ massShell 1 0 := by
      rw [mem_massShell_iff, minkowskiProduct_self_eq_of_mem_orbit (masslessOrbitEquiv hm ht k).2,
        hm, zero_mul, zero_pow two_ne_zero]
      exact ⟨rfl, timeComponent_pos_of_mem_orbit hm.ge ht (masslessOrbitEquiv hm ht k).2⟩
    have hi : i + 1 ≠ i := by fin_cases i <;> decide
    have h := apply_inr_eq_of_mem_massShell_zero_of_add_nonpos hK hk (i + 1)
    simp only [hi, ↓reduceIte] at h
    rw [SetLike.mem_coe, LinearMap.mem_ker, PiLp.projₗ_apply,
      ← spatialPart_masslessOrbitEquiv hm ht k, spatialPart_apply_eq_toCoord, h]
  · have h1 := h ▸ Submodule.mem_top (x := EuclideanSpace.single (i + 1) (1 : ℝ))
    simp at h1

/-- Almost every four-momentum `k` of the orbit has `k (Sum.inl 0) + k (Sum.inr i) > 0`. Here
`k (Sum.inl 0)` is the time component and `k (Sum.inr i)` the component along the axis `i`. For
the z axis this is the positive light-front momentum, where the light-front boost is
continuous. -/
lemma ae_masslessOrbitMeasure_add_pos (i : Fin 3) :
    ∀ᵐ k : MulAction.orbit (restricted 3) q ∂masslessOrbitMeasure hm ht,
      0 < (k : Vector 3) (Sum.inl 0) + (k : Vector 3) (Sum.inr i) :=
  ae_iff.mpr (by simpa only [not_lt] using masslessOrbitMeasure_setOf_add_nonpos hm ht i)

/-!
## B. Lorentz invariance
-/

/-- The future massless orbit measure is invariant under restricted Lorentz transformations.
The spatial Jacobian cancels the change in the inverse energy weight. -/
instance smulInvariantMeasure_masslessOrbitMeasure :
    SMulInvariantMeasure (restricted 3) _ (masslessOrbitMeasure hm ht) where
  measure_preimage_smul Λ s hs := by
    have he : MeasurableEmbedding (Subtype.val : {p : P // p ≠ 0} → P) :=
      .subtypeVal (measurableSet_singleton 0).compl
    have hmΛ := measurable_const_smul (α := MulAction.orbit (restricted 3) q) Λ
    have hF : (fun x => (Λ • onShellMomentum q x).spatialPart) ∘ Subtype.val =
        Subtype.val ∘ (masslessOrbitEquiv hm ht).symm ∘ (fun k => Λ • k) ∘
          masslessOrbitEquiv hm ht := rfl
    have hI := setLIntegral_image_spatialPart_smul_onShellMomentum q Λ hm.ge
      (he.measurableSet_image' ((masslessOrbitEquiv hm ht).measurable (hmΛ hs))) (by
        rintro _ ⟨p, -, rfl⟩
        rw [hm, add_zero]
        exact pow_pos (norm_pos_iff.mpr p.2) 2)
    simp only [hm, add_zero, Real.sqrt_sq_eq_abs, abs_norm] at hI
    rw [masslessOrbitMeasure_apply hm ht (hmΛ hs), masslessOrbitMeasure_apply hm ht hs, ← hI,
      ← Set.image_comp, hF, Set.image_comp, Set.image_comp, Set.image_comp,
      Set.image_preimage_eq _ (masslessOrbitEquiv hm ht).surjective,
      Set.image_preimage_eq _ (MulAction.surjective Λ),
      MeasurableEquiv.image_eq_preimage_symm, MeasurableEquiv.symm_symm]

/-!
## C. Integrals in spatial coordinates
-/

/-- A property holds for almost every four-momentum on the orbit if and only if it holds at the
four-momenta of almost all nonzero spatial momenta `p`. The density of the measure is positive
away from `p = 0`, and the single point `0` has no volume. So the measure has the same null sets
as Lebesgue measure in spatial coordinates. -/
lemma ae_masslessOrbitMeasure_iff {r : MulAction.orbit (restricted 3) q → Prop} :
    (∀ᵐ k ∂masslessOrbitMeasure hm ht, r k) ↔
      ∀ᵐ p : P, ∀ hp : p ≠ 0, r (masslessOrbitEquiv hm ht ⟨p, hp⟩) := by
  have he : MeasurableEmbedding (Subtype.val : {p : P // p ≠ 0} → P) :=
    .subtypeVal (measurableSet_singleton 0).compl
  rw [masslessOrbitMeasure, (masslessOrbitEquiv hm ht).measurableEmbedding.ae_map_iff]
  have hr : (∀ᵐ p ∂(volume.withDensity fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))).comap
        (Subtype.val : {p : P // p ≠ 0} → P), r (masslessOrbitEquiv hm ht p)) ↔
      ∀ᵐ p ∂(volume.withDensity fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))).comap
        (Subtype.val : {p : P // p ≠ 0} → P),
        ∀ hp : p.val ≠ 0, r (masslessOrbitEquiv hm ht ⟨p.val, hp⟩) :=
    ⟨fun h => h.mono fun p hp _ => hp, fun h => h.mono fun p hp => hp p.2⟩
  have hmap : ((volume.withDensity fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))).comap
      (Subtype.val : {p : P // p ≠ 0} → P)).map Subtype.val =
      (volume.withDensity fun p : P => ENNReal.ofReal (1 / (2 * ‖p‖))).restrict {0}ᶜ :=
    map_comap_subtypeVal (measurableSet_singleton 0).compl _
  rw [hr, ← he.ae_map_iff (p := fun p => ∀ hp : p ≠ 0, r (masslessOrbitEquiv hm ht ⟨p, hp⟩)),
    hmap,
    ae_restrict_iff' (measurableSet_singleton 0).compl, ae_withDensity_iff (by fun_prop)]
  simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨fun h => h.mono fun p hp hp0 =>
      hp (one_div_pos.2 (mul_pos two_pos (norm_pos_iff.2 hp0))) hp0 hp0,
    fun h => h.mono fun p hp _ hp0 => hp⟩

/-- A function `f` on the orbit is integrable if and only if, in the nonzero spatial momentum
coordinates `p`, the function `f` divided by twice the length `‖p‖` is integrable for Lebesgue
measure. At the excluded point `p = 0` this function is set to zero. -/
lemma integrable_masslessOrbitMeasure_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : MulAction.orbit (restricted 3) q → E} :
    Integrable f (masslessOrbitMeasure hm ht) ↔
      Integrable (fun p : P => if hp : p = 0 then 0 else
        (1 / (2 * ‖p‖)) • f (masslessOrbitEquiv hm ht ⟨p, hp⟩)) := by
  set G : P → E := fun p => if hp : p = 0 then 0 else f (masslessOrbitEquiv hm ht ⟨p, hp⟩)
  have hG : f ∘ masslessOrbitEquiv hm ht = G ∘ (Subtype.val : {p : P // p ≠ 0} → P) :=
    funext fun p => by simp [G, p.2]
  have hS : Function.support G ⊆ {0}ᶜ := fun p hp h0 => hp (by
    rw [Set.mem_singleton_iff] at h0
    simp [G, h0])
  rw [masslessOrbitMeasure, integrable_map_equiv, hG]
  refine (integrableOn_iff_comap_subtypeVal (measurableSet_singleton (0 : P)).compl).symm.trans ?_
  rw [integrableOn_iff_integrable_of_support_subset hS, integrable_withDensity_iff_integrable_smul'
    (by fun_prop) (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integrable_congr (ae_of_all _ fun p => ?_)
  by_cases hp : p = 0 <;> simp [G, hp]

/-- The integral of a function `f` over the orbit is the Lebesgue integral over nonzero spatial
momenta `p` of `f` divided by twice the length `‖p‖`. At the excluded point `p = 0` the integrand
is set to zero. This is the familiar `∫ d³p / (2 ‖p‖)` of a massless particle. -/
lemma integral_masslessOrbitMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : MulAction.orbit (restricted 3) q → E) :
    ∫ k, f k ∂masslessOrbitMeasure hm ht =
      ∫ p : P, if hp : p = 0 then 0 else
        (1 / (2 * ‖p‖)) • f (masslessOrbitEquiv hm ht ⟨p, hp⟩) := by
  set G : P → E := fun p => if hp : p = 0 then 0 else f (masslessOrbitEquiv hm ht ⟨p, hp⟩)
  have hG : (fun p : {p : P // p ≠ 0} => f (masslessOrbitEquiv hm ht p)) =
      fun p => G p.val := funext fun p => by simp [G, p.2]
  rw [masslessOrbitMeasure, integral_map_equiv, hG]
  refine (integral_subtype_comap (measurableSet_singleton (0 : P)).compl G).trans ?_
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by simp_all [G],
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  by_cases hp : p = 0 <;> simp [G, hp]

/-!
## D. Momentum reversal
-/

/-- Reversing the momentum keeps the invariant measure on the massless orbit. -/
lemma measurePreserving_momentumReversal_masslessOrbitMeasure :
    MeasurePreserving (momentumReversal q) (masslessOrbitMeasure hm ht)
      (masslessOrbitMeasure hm ht) := by
  have he : MeasurableEmbedding (Subtype.val : {p : P // p ≠ 0} → P) :=
    .subtypeVal (measurableSet_singleton 0).compl
  refine ⟨(momentumReversal q).measurable, Measure.ext fun s hs => ?_⟩
  rw [Measure.map_apply (momentumReversal q).measurable hs,
    masslessOrbitMeasure_apply hm ht ((momentumReversal q).measurable hs),
    masslessOrbitMeasure_apply hm ht hs]
  have h : Subtype.val '' (masslessOrbitEquiv hm ht ⁻¹' (momentumReversal q ⁻¹' s)) =
      Neg.neg ⁻¹' (Subtype.val '' (masslessOrbitEquiv hm ht ⁻¹' s)) := by
    ext p
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨-x.1, neg_ne_zero.2 x.2⟩, by rwa [masslessOrbitEquiv_neg], rfl⟩
    · rintro ⟨x, hx, hxp⟩
      refine ⟨⟨-x.1, neg_ne_zero.2 x.2⟩, ?_, by simp [hxp]⟩
      rwa [masslessOrbitEquiv_neg, momentumReversal_momentumReversal]
  rw [h, ← (Measure.measurePreserving_neg (volume : Measure P)).setLIntegral_comp_preimage
    (he.measurableSet_image' ((masslessOrbitEquiv hm ht).measurable hs)) (by fun_prop)]
  simp only [norm_neg]

/-- Almost no particle of the massless orbit moves along the positive direction of a coordinate
axis. -/
lemma ae_masslessOrbitMeasure_sub_pos (i : Fin 3) :
    ∀ᵐ k : MulAction.orbit (restricted 3) q ∂masslessOrbitMeasure hm ht,
      0 < (k : Vector 3) (Sum.inl 0) - (k : Vector 3) (Sum.inr i) := by
  filter_upwards [(measurePreserving_momentumReversal_masslessOrbitMeasure hm
    ht).quasiMeasurePreserving.ae (ae_masslessOrbitMeasure_add_pos hm ht i)] with k hk
  rwa [momentumReversal_apply_inr, ← timeComponent_eq_apply_inl_zero,
    timeComponent_momentumReversal, timeComponent_eq_apply_inl_zero, ← sub_eq_add_neg] at hk

end Lorentz.Vector
