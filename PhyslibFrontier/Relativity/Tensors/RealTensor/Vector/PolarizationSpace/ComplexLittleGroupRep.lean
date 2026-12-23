/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.Vector.PolarizationSpace.LittleGroupRep
/-!

# The spin representation of the little group on complex polarizations

## i. Overview

The polarizations of a vector particle with four-momentum `k`, the space
`Lorentz.Vector.PolarizationSpace k`, form a real vector space. The little group of `k` acts on
it through `Lorentz.Vector.PolarizationSpace.littleGroupRep k`. Quantum states, however, live in
complex vector spaces. The circular polarizations of a photon, such as `e_x + i e_y`, have complex
coefficients, and only over the complex numbers does the little group of a photon act on a single
polarization by a phase.

In this module we extend the action to the complex polarizations. They are the complex
combinations of real polarizations, the tensor product `ℂ ⊗[ℝ] PolarizationSpace k`. A
little-group element acts on `a ⊗ₜ ε`, the polarization `ε` with the complex coefficient `a`, by
acting on `ε` and keeping `a`. This is the base change of `littleGroupRep k` to the complex
numbers, through Mathlib's `Module.End.baseChangeHom`. The circular polarizations of a photon,
`Lorentz.Vector.circularPolarization`, are built on this representation.

## ii. Key results

- `Lorentz.Vector.PolarizationSpace.complexLittleGroupRep` : the action of the little group of a
  four-momentum on the complex polarizations.
- `Lorentz.Vector.PolarizationSpace.complexLittleGroupRep_tmul` : a little-group element acts on a
  polarization with a complex coefficient by acting on the polarization.
- `Lorentz.Vector.PolarizationSpace.complexLittleGroupRep_eq_of_littleGroupRep_eq` : two
  little-group elements that act in the same way on the real polarizations act in the same way on
  the complex ones.

## iii. Table of contents

- A. The spin representation on complex polarizations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, for the little group of a four-momentum and the representations it
  induces. <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace Vector

namespace PolarizationSpace

open MatrixGroups SL2C TensorProduct

/-!

## A. The spin representation on complex polarizations

-/

/-- The spin representation of the little group of the four-momentum `k` on the complex
polarizations, the complex combinations `ℂ ⊗[ℝ] PolarizationSpace k` of real polarizations. The
little group here is the group of `SL(2, ℂ)` matrices `A` whose Lorentz transformation
`toLorentzGroup A` leaves `k` unchanged. Such a matrix acts on the real polarizations through
`littleGroupRep k`, and keeps the complex coefficients. -/
noncomputable def complexLittleGroupRep (k : Vector) :
    Representation ℂ ((MulAction.stabilizer (LorentzGroup.restricted 3) k).comap
      toRestrictedLorentzGroup) (ℂ ⊗[ℝ] PolarizationSpace k) :=
  (Module.End.baseChangeHom ℝ ℂ (PolarizationSpace k)).toMonoidHom.comp (littleGroupRep k)

variable {k : Vector}

/-- A little-group element of the four-momentum `k` acts on the complex polarizations by the
complex-linear extension of its action `littleGroupRep k` on the real polarizations. -/
lemma complexLittleGroupRep_apply
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) k).comap toRestrictedLorentzGroup) :
    complexLittleGroupRep k A = (littleGroupRep k A).baseChange ℂ :=
  rfl

/-- Two little-group elements that act in the same way on the real polarizations act in the same
way on the complex polarizations. -/
lemma complexLittleGroupRep_eq_of_littleGroupRep_eq
    {A B : (MulAction.stabilizer (LorentzGroup.restricted 3) k).comap toRestrictedLorentzGroup}
    (h : littleGroupRep k A = littleGroupRep k B) :
    complexLittleGroupRep k A = complexLittleGroupRep k B := by
  rw [complexLittleGroupRep_apply, complexLittleGroupRep_apply, h]

/-- An element `A` of the little group of the four-momentum `k` acts on the polarization `ε` with
the complex coefficient `a` by acting on `ε` through `littleGroupRep k` and keeping `a`. -/
@[simp]
lemma complexLittleGroupRep_tmul
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) k).comap toRestrictedLorentzGroup)
    (a : ℂ) (ε : PolarizationSpace k) :
    complexLittleGroupRep k A (a ⊗ₜ ε) = a ⊗ₜ littleGroupRep k A ε :=
  LinearMap.baseChange_tmul _ a ε

end PolarizationSpace

end Vector

end Lorentz
