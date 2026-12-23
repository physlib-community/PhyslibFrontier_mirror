/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessOrbitEquiv
public import Mathlib.MeasureTheory.Group.Action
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

## ii. Key results

- `masslessOrbitMeasure` : a nonzero, σ-finite measure on the orbit.
- `masslessOrbitMeasure_setOf_add_nonpos` : the particles moving along the negative direction of
  an axis carry no measure.
- `smulInvariantMeasure_masslessOrbitMeasure` : Lorentz invariance by change of variables.

## iii. Table of contents

- A. The measure in spatial coordinates
- B. Lorentz invariance

## iv. References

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
    have hmΛ := measurable_smul_orbit q Λ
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

end Lorentz.Vector
