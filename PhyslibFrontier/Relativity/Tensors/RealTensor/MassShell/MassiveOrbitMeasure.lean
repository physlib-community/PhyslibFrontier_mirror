/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MassiveOrbitEquiv
public import Mathlib.MeasureTheory.Group.Action
/-!
# Invariant measure on a future massive momentum orbit

## i. Overview

We integrate over the future massive orbit through the four-momentum `q` using spatial
Lebesgue measure divided by twice the time component. This component is the energy divided
by the speed of light. Under a restricted Lorentz transformation the spatial Jacobian
cancels the change in this density.

## ii. Key results

- `massiveOrbitMeasure` : a nonzero, σ-finite measure on the orbit.
- `smulInvariantMeasure_massiveOrbitMeasure` : Lorentz invariance by change of variables.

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

/-!
## B. Lorentz invariance
-/

/-- The future massive orbit measure is invariant under restricted Lorentz transformations.
The spatial Jacobian cancels the change in the inverse energy weight. -/
instance smulInvariantMeasure_massiveOrbitMeasure :
    SMulInvariantMeasure (restricted 3) _ (massiveOrbitMeasure hm ht) where
  measure_preimage_smul Λ s hs := by
    let e := massiveOrbitEquiv hm ht
    let F := fun p : P => (Λ • (e p).val).spatialPart
    have hd : Differentiable ℝ F := differentiable_spatialPart_smul_massiveOrbitEquiv hm ht Λ
    have he (p : P) : e (F p) = Λ • e p :=
      massiveOrbitEquiv_spatialPart_smul hm ht Λ p
    have hb : Function.Bijective F := bijective_spatialPart_smul_massiveOrbitEquiv hm ht Λ
    have hmΛ := measurable_smul_orbit q Λ
    rw [massiveOrbitMeasure_apply hm ht (hmΛ hs), massiveOrbitMeasure_apply hm ht hs]
    let t := e ⁻¹' ((fun k => Λ • k) ⁻¹' s)
    have him : F '' t = e ⁻¹' s := by
      rw [show t = F ⁻¹' (e ⁻¹' s) by ext p; simp [t, he], Set.image_preimage_eq _ hb.2]
    rw [← him, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
      (e.measurable (hmΛ hs)) (fun p _ => (hd p).hasFDerivAt.hasFDerivWithinAt) hb.1.injOn]
    refine setLIntegral_congr_fun (e.measurable (hmΛ hs)) fun p _ => ?_
    have ht' : (Λ • (e p).val).timeComponent = √(‖F p‖ ^ 2 + ⟪q, q⟫ₘ) :=
      (congrArg (fun k => k.val.timeComponent) (he p).symm).trans
        (timeComponent_massiveOrbitEquiv hm ht (F p))
    rw [det_fderiv_spatialPart_smul_massiveOrbitEquiv hm ht Λ, ht',
      timeComponent_massiveOrbitEquiv, abs_of_pos (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp

end Lorentz.Vector
