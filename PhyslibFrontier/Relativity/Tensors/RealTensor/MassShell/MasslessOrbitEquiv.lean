/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.MomentumReversal
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.OnShellMomentum
/-!
# Spatial coordinates on a future massless momentum orbit

## i. Overview

On the orbit of a future null momentum `q`, such as the four-momentum of a photon, the energy
divided by the speed of light is the length `‖p‖` of the spatial momentum. The spatial momentum
cannot vanish, since the zero four-vector is its own orbit. Every nonzero spatial momentum is the
spatial part of exactly one four-momentum of the orbit, its on-shell four-momentum
(`OnShellMomentum.lean`). So the nonzero spatial momenta give global coordinates on the orbit.
This is the massless counterpart of `MassiveOrbitEquiv.lean`, where every spatial momentum occurs.
Parity and time reversal reverse the momentum of the particle. In these coordinates this is the
reversal `p ↦ -p` of the spatial momentum.

## ii. Key results

- `masslessOrbitEquiv` : nonzero spatial momentum parametrizes the future massless orbit
  measurably.
- `exists_timeComponent_masslessOrbitEquiv_eq` : every positive time component occurs.
- `continuous_masslessOrbitEquiv_symm` : the spatial momentum depends continuously on the
  four-momentum of the orbit.
- `masslessOrbitEquiv_neg` : momentum reversal is the reversal of the spatial momentum.

## iii. Table of contents

- A. Spatial coordinates
- B. Momentum reversal in spatial coordinates

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, pp. 186–187 (the positive-energy massless momentum orbits under the
  restricted Lorentz group).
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

/-!
## A. Spatial coordinates
-/

variable {q : Vector 3} (hm : ⟪q, q⟫ₘ = 0) (ht : 0 < q.timeComponent)

local notation "P" => EuclideanSpace ℝ (Fin 3)

/-- The nonzero spatial momenta `p` parametrize the restricted Lorentz orbit of a future null
four-momentum `q`. The energy divided by the speed of light is `‖p‖`. A four-momentum of the
orbit has positive energy, so being null it has nonzero spatial momentum. -/
def masslessOrbitEquiv : {p : P // p ≠ 0} ≃ᵐ MulAction.orbit (restricted 3) q where
  toFun p := ⟨onShellMomentum q p, onShellMomentum_mem_orbit q ht (by
    rw [hm, add_zero]
    exact pow_pos (norm_pos_iff.mpr p.2) 2)⟩
  invFun k := ⟨k.val.spatialPart, fun h => by
    have hs := minkowskiProduct_self_eq_of_mem_orbit k.property
    rw [minkowskiProduct_self_eq_sq_sub, h, norm_zero, hm] at hs
    exact (timeComponent_pos_of_mem_orbit hm.ge ht k.property).ne' (by simpa using hs)⟩
  left_inv _ := rfl
  right_inv k := Subtype.ext (onShellMomentum_spatialPart q
    (minkowskiProduct_self_eq_of_mem_orbit k.property)
    (timeComponent_pos_of_mem_orbit hm.ge ht k.property).le)
  measurable_toFun :=
    (((continuous_onShellMomentum q).comp continuous_subtypeVal).subtype_mk _).measurable
  measurable_invFun :=
    ((((spatialCLM 3).continuous.comp continuous_subtypeVal).subtype_mk _)).measurable

lemma masslessOrbitEquiv_apply_val (p : {p : P // p ≠ 0}) :
    (masslessOrbitEquiv hm ht p).val = onShellMomentum q p := rfl

/-- On the massless orbit, the energy divided by the speed of light is the length of the
spatial momentum. -/
lemma timeComponent_masslessOrbitEquiv (p : {p : P // p ≠ 0}) :
    (masslessOrbitEquiv hm ht p).val.timeComponent = ‖p.val‖ := by
  rw [masslessOrbitEquiv_apply_val, timeComponent_onShellMomentum, hm, add_zero,
    Real.sqrt_sq (norm_nonneg _)]

/-- Every positive value `r` of energy divided by the speed of light occurs on the massless
orbit. -/
lemma exists_timeComponent_masslessOrbitEquiv_eq {r : ℝ} (hr : 0 < r) :
    ∃ p : {p : P // p ≠ 0}, (masslessOrbitEquiv hm ht p).val.timeComponent = r := by
  have hs : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  refine ⟨⟨r • EuclideanSpace.single 0 1, smul_ne_zero hr.ne' (by simp)⟩, ?_⟩
  rw [timeComponent_masslessOrbitEquiv, norm_smul, hs, mul_one, Real.norm_of_nonneg hr.le]

lemma spatialPart_masslessOrbitEquiv (p : {p : P // p ≠ 0}) :
    (masslessOrbitEquiv hm ht p).val.spatialPart = p.val := rfl

lemma masslessOrbitEquiv_symm_apply_val (k : MulAction.orbit (restricted 3) q) :
    ((masslessOrbitEquiv hm ht).symm k).val = k.val.spatialPart := rfl

/-- The four-momentum of the orbit depends continuously on its nonzero spatial momentum. -/
lemma continuous_masslessOrbitEquiv : Continuous (masslessOrbitEquiv hm ht) :=
  continuous_induced_rng.2 ((continuous_onShellMomentum q).comp continuous_subtypeVal)

/-- The nonzero spatial momentum of a four-momentum of the orbit depends continuously on it. -/
lemma continuous_masslessOrbitEquiv_symm : Continuous (masslessOrbitEquiv hm ht).symm :=
  (((spatialCLM 3).continuous.comp continuous_subtypeVal).subtype_mk _)

/-!
## B. Momentum reversal in spatial coordinates
-/

/-- In spatial momentum coordinates, momentum reversal on the massless orbit is the reversal of
the spatial momentum. -/
lemma masslessOrbitEquiv_neg (p : {p : P // p ≠ 0}) :
    masslessOrbitEquiv hm ht ⟨-p.1, neg_ne_zero.2 p.2⟩ =
      momentumReversal q (masslessOrbitEquiv hm ht p) :=
  (masslessOrbitEquiv hm ht).symm.injective (Subtype.ext (by
    rw [MeasurableEquiv.symm_apply_apply, masslessOrbitEquiv_symm_apply_val,
      spatialPart_momentumReversal, spatialPart_masslessOrbitEquiv]))

end Lorentz.Vector
