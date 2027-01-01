/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.MomentumReversal
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.OnShellMomentum
/-!
# Spatial coordinates on a future massive momentum orbit

## i. Overview

On the orbit of a future timelike momentum `q`, the time component is the positive square
root of the squared spatial norm plus `⟪q, q⟫ₘ`. Thus spatial momentum gives global coordinates:
every spatial momentum is the spatial part of exactly one four-momentum of the orbit, its
on-shell four-momentum (`OnShellMomentum.lean`). These coordinates are continuous both ways, so
four-momenta of the orbit are close exactly when their spatial momenta are. The Jacobian of a
Lorentz transformation in these coordinates is proved there, for massive and massless shells
alike. Momentum reversal, the action of parity and time reversal on the orbit, reverses the
spatial momentum coordinates.

## ii. Key results

- `massiveOrbitEquiv` : spatial momentum parametrizes the orbit measurably.
- `continuous_massiveOrbitEquiv_symm` : the spatial momentum depends continuously on the
  four-momentum of the orbit.
- `exists_timeComponent_massiveOrbitEquiv_eq` : every time component from `√⟪q, q⟫ₘ` (the mass
  times the speed of light) upwards occurs.
- `bijective_spatialPart_smul_massiveOrbitEquiv` : a restricted Lorentz transformation acts
  bijectively on spatial momenta.
- `massiveOrbitEquiv_neg` : momentum reversal reverses the spatial momentum coordinates.

## iii. Table of contents

- A. Spatial coordinates
- B. Lorentz transformations in spatial coordinates
- C. Momentum reversal in spatial coordinates

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part A, pp. 186–187 (the positive-energy massive momentum orbits under the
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

variable {q : Vector 3} (hm : 0 < ⟪q, q⟫ₘ) (ht : 0 < q.timeComponent)

local notation "P" => EuclideanSpace ℝ (Fin 3)

/-- Spatial momentum `p` parametrizes the restricted Lorentz orbit of a future timelike
four-momentum `q`. The time component is `√(‖p‖² + ⟪q, q⟫ₘ)`. We take the positive root
because future timelike momenta have positive time component. -/
def massiveOrbitEquiv : P ≃ᵐ MulAction.orbit (restricted 3) q where
  toFun p := ⟨onShellMomentum q p, onShellMomentum_mem_orbit q ht (by positivity)⟩
  invFun k := k.val.spatialPart
  left_inv _ := rfl
  right_inv k := Subtype.ext (onShellMomentum_spatialPart q
    (minkowskiProduct_self_eq_of_mem_orbit k.property)
    (timeComponent_pos_of_mem_orbit hm.le ht k.property).le)
  measurable_toFun :=
    ((continuous_onShellMomentum q).subtype_mk _).measurable
  measurable_invFun := ((spatialCLM 3).continuous.comp continuous_subtypeVal).measurable

lemma massiveOrbitEquiv_apply_val (p : P) :
    (massiveOrbitEquiv hm ht p).val = onShellMomentum q p := rfl

lemma timeComponent_massiveOrbitEquiv (p : P) :
    (massiveOrbitEquiv hm ht p).val.timeComponent = √(‖p‖ ^ 2 + ⟪q, q⟫ₘ) := rfl

/-- Every real number `r` of at least `√⟪q, q⟫ₘ` is the time component of a four-momentum of the
orbit. Here `q` is the reference four-momentum, and `√⟪q, q⟫ₘ` the product of the mass and the
speed of light. -/
lemma exists_timeComponent_massiveOrbitEquiv_eq {r : ℝ} (hr : √⟪q, q⟫ₘ ≤ r) :
    ∃ p : P, (massiveOrbitEquiv hm ht p).val.timeComponent = r := by
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have hs : ‖EuclideanSpace.single (0 : Fin 3) (1 : ℝ)‖ = 1 := by simp
  refine ⟨√(r ^ 2 - ⟪q, q⟫ₘ) • EuclideanSpace.single 0 1, ?_⟩
  rw [timeComponent_massiveOrbitEquiv, norm_smul, hs, mul_one,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (sub_nonneg.2 ((Real.sqrt_le_left hr0).1 hr)), sub_add_cancel, Real.sqrt_sq hr0]

lemma spatialPart_massiveOrbitEquiv (p : P) :
    (massiveOrbitEquiv hm ht p).val.spatialPart = p := rfl

lemma massiveOrbitEquiv_symm_apply (k : MulAction.orbit (restricted 3) q) :
    (massiveOrbitEquiv hm ht).symm k = k.val.spatialPart := rfl

/-- The four-momentum of the orbit depends continuously on its spatial momentum. -/
lemma continuous_massiveOrbitEquiv : Continuous (massiveOrbitEquiv hm ht) :=
  continuous_induced_rng.2 (continuous_onShellMomentum q)

/-- The spatial momentum of a four-momentum of the orbit depends continuously on it. -/
lemma continuous_massiveOrbitEquiv_symm : Continuous (massiveOrbitEquiv hm ht).symm :=
  (spatialCLM 3).continuous.comp continuous_subtypeVal

/-!
## B. Lorentz transformations in spatial coordinates
-/

/-- On a massive shell every spatial momentum has positive energy, so the four-momentum depends
differentiably on the spatial momentum everywhere. -/
lemma differentiable_massiveOrbitEquiv_val :
    Differentiable ℝ (fun x => (massiveOrbitEquiv hm ht x).val) := by
  simp only [massiveOrbitEquiv_apply_val]
  exact fun p => differentiableAt_onShellMomentum q (by positivity)

variable (Λ : restricted 3)

lemma differentiable_spatialPart_smul_massiveOrbitEquiv :
    Differentiable ℝ (fun x => (Λ • (massiveOrbitEquiv hm ht x).val).spatialPart) := by
  simp only [massiveOrbitEquiv_apply_val]
  exact fun p => differentiableAt_spatialPart_smul_onShellMomentum q Λ (by positivity)

/-- Reconstructing the four-momentum after the spatial change of variables gives
exactly the Lorentz transform of the original four-momentum. -/
lemma massiveOrbitEquiv_spatialPart_smul (p : P) :
    massiveOrbitEquiv hm ht (Λ • (massiveOrbitEquiv hm ht p).val).spatialPart =
      Λ • massiveOrbitEquiv hm ht p :=
  (massiveOrbitEquiv hm ht).apply_symm_apply (Λ • massiveOrbitEquiv hm ht p)

/-- The restricted Lorentz action is bijective in spatial momentum coordinates. -/
lemma bijective_spatialPart_smul_massiveOrbitEquiv :
    Function.Bijective (fun p => (Λ • (massiveOrbitEquiv hm ht p).val).spatialPart) :=
  (massiveOrbitEquiv hm ht).symm.bijective.comp
    ((MulAction.toPerm Λ).bijective.comp (massiveOrbitEquiv hm ht).bijective)

/-!
## C. Momentum reversal in spatial coordinates
-/

/-- In spatial momentum coordinates, momentum reversal on the orbit is the reversal of the spatial
momentum. -/
lemma massiveOrbitEquiv_neg (p : P) :
    massiveOrbitEquiv hm ht (-p) = momentumReversal q (massiveOrbitEquiv hm ht p) :=
  (massiveOrbitEquiv hm ht).symm.injective (by
    rw [MeasurableEquiv.symm_apply_apply, massiveOrbitEquiv_symm_apply,
      spatialPart_momentumReversal, ← massiveOrbitEquiv_symm_apply hm ht,
      MeasurableEquiv.symm_apply_apply])

end Lorentz.Vector
