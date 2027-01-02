/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Restricted.Orbit
public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import PhyslibFrontier.Relativity.LorentzGroup.Rotations
/-!

# Momentum reversal on a momentum orbit

## i. Overview

Parity and time reversal both reverse the momentum of a particle and keep its energy. On a
four-momentum they act as Physlib's parity transformation `LorentzGroup.parity`, which reverses the
spatial components. Neither is a proper orthochronous Lorentz transformation. Still, in `3 + 1`
dimensions the reversed four-momentum has the same Minkowski square and the same energy, so it lies
in the same orbit of the restricted Lorentz group (`Lorentz.Vector.parity_smul_mem_orbit`). In this
module we define momentum reversal `Lorentz.Vector.momentumReversal q` as a map of the orbit of the
four-momentum `q` to itself. It is what parity and time reversal do to the momentum of a
one-particle wave function.

Reversing the momentum twice gives back the four-momentum. The energy does not change. Each
spatial component changes sign, and the length of the spatial momentum does not change. The
component of the reversed four-momentum along a four-vector `a` is the component of the original
one along the parity transform of `a`. Momentum reversal is a measurable bijection with measurable
inverse. It commutes with every rotation, since reversing the momentum and then rotating it gives
the same four-momentum as rotating first.

## ii. Key results

- `Lorentz.Vector.momentumReversal` : momentum reversal on the orbit of a four-momentum.
- `Lorentz.Vector.momentumReversal_momentumReversal` : reversing the momentum twice changes
  nothing.
- `Lorentz.Vector.timeComponent_momentumReversal` : momentum reversal keeps the energy.
- `Lorentz.Vector.momentumReversal_apply_inr` : momentum reversal reverses each spatial
  component.
- `Lorentz.Vector.ofReal_momentumReversal_apply` : momentum reversal multiplies each component,
  read as a complex number, by the diagonal entry of the Minkowski matrix.
- `Lorentz.Vector.norm_spatialPart_momentumReversal` : momentum reversal keeps the length of the
  spatial momentum.
- `Lorentz.Vector.minkowskiProduct_momentumReversal` : the component along a four-vector after
  momentum reversal is the component along the parity transform of that four-vector.
- `Lorentz.Vector.momentumReversal_smul_of_mem_rotations` : momentum reversal commutes with
  rotations.

## iii. Table of contents

- A. Momentum reversal

## iv. References

* Wikipedia contributors, Parity (physics), the introduction, for parity as the flip of the sign
  of the three spatial coordinates. <https://en.wikipedia.org/wiki/Parity_(physics)>.
  [ref: wikipedia_parity_physics]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, momentum orbits.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public noncomputable section

namespace Lorentz

namespace Vector

open LorentzGroup

/-!

## A. Momentum reversal

-/

/-- Momentum reversal on the orbit of the four-momentum `q` under the restricted Lorentz group. It
reverses the spatial components of each four-momentum of the orbit and keeps its time component.
This is how parity and time reversal act on the momentum of a particle. -/
def momentumReversal (q : Vector 3) :
    MulAction.orbit (restricted 3) q ≃ᵐ MulAction.orbit (restricted 3) q where
  toFun k := ⟨(parity : LorentzGroup 3) • (k : Vector 3), parity_smul_mem_orbit k.2⟩
  invFun k := ⟨(parity : LorentzGroup 3) • (k : Vector 3), parity_smul_mem_orbit k.2⟩
  left_inv k := Subtype.ext (parity_smul_parity_smul (k : Vector 3))
  right_inv k := Subtype.ext (parity_smul_parity_smul (k : Vector 3))
  measurable_toFun :=
    (((continuous_const_smul _).comp continuous_subtypeVal).subtype_mk _).measurable
  measurable_invFun :=
    (((continuous_const_smul _).comp continuous_subtypeVal).subtype_mk _).measurable

variable {q : Vector 3}

lemma coe_momentumReversal_apply (k : MulAction.orbit (restricted 3) q) :
    (momentumReversal q k : Vector 3) = (parity : LorentzGroup 3) • (k : Vector 3) := rfl

/-- Momentum reversal is its own inverse. -/
@[simp]
lemma momentumReversal_symm : (momentumReversal q).symm = momentumReversal q := rfl

/-- Reversing the momentum of a four-momentum twice gives it back. -/
@[simp]
lemma momentumReversal_momentumReversal (k : MulAction.orbit (restricted 3) q) :
    momentumReversal q (momentumReversal q k) = k :=
  (momentumReversal q).symm_apply_apply k

/-- Reversing the momentum keeps the energy of a four-momentum. -/
lemma timeComponent_momentumReversal (k : MulAction.orbit (restricted 3) q) :
    (momentumReversal q k : Vector 3).timeComponent = (k : Vector 3).timeComponent :=
  timeComponent_parity_smul _

/-- Reversing the momentum reverses the spatial part of a four-momentum. -/
lemma spatialPart_momentumReversal (k : MulAction.orbit (restricted 3) q) :
    (momentumReversal q k : Vector 3).spatialPart = -(k : Vector 3).spatialPart :=
  spatialPart_parity_smul _

/-- Reversing the momentum reverses each spatial component of a four-momentum. -/
lemma momentumReversal_apply_inr (k : MulAction.orbit (restricted 3) q) (i : Fin 3) :
    (momentumReversal q k : Vector 3) (Sum.inr i) = -(k : Vector 3) (Sum.inr i) := by
  rw [coe_momentumReversal_apply, parity_smul_apply, minkowskiMatrix.inr_i_inr_i, neg_one_mul]

/-- Reversing the momentum multiplies each component of a four-momentum, read as a complex number,
by the diagonal entry of the Minkowski matrix. -/
lemma ofReal_momentumReversal_apply (k : MulAction.orbit (restricted 3) q) (μ : Fin 1 ⊕ Fin 3) :
    (((momentumReversal q k : Vector 3) μ : ℝ) : ℂ) =
      (minkowskiMatrix μ μ : ℂ) * (((k : Vector 3) μ : ℝ) : ℂ) := by
  rw [coe_momentumReversal_apply, ofReal_parity_smul_apply]

/-- Reversing the momentum keeps the length of the spatial momentum. -/
lemma norm_spatialPart_momentumReversal (k : MulAction.orbit (restricted 3) q) :
    ‖(momentumReversal q k : Vector 3).spatialPart‖ = ‖(k : Vector 3).spatialPart‖ := by
  rw [spatialPart_momentumReversal, norm_neg]

/-- The component of the reversed four-momentum along the four-vector `a` is the component of the
original four-momentum along the parity transform of `a`. -/
lemma minkowskiProduct_momentumReversal (k : MulAction.orbit (restricted 3) q) (a : Vector 3) :
    ⟪(momentumReversal q k : Vector 3), a⟫ₘ =
      ⟪(k : Vector 3), (parity : LorentzGroup 3) • a⟫ₘ :=
  minkowskiProduct_parity_smul_left _ _

/-- Momentum reversal commutes with every rotation. -/
lemma momentumReversal_smul_of_mem_rotations {Λ : restricted 3} (hΛ : Λ.1 ∈ Rotations 3)
    (k : MulAction.orbit (restricted 3) q) :
    momentumReversal q (Λ • k) = Λ • momentumReversal q k := by
  refine Subtype.ext ?_
  rw [coe_momentumReversal_apply, MulAction.orbit.coe_smul, MulAction.orbit.coe_smul,
    coe_momentumReversal_apply, Subgroup.smul_def, Subgroup.smul_def]
  exact (rotation_smul_parity_smul ⟨Λ.1, hΛ⟩ _).symm

end Vector

end Lorentz
