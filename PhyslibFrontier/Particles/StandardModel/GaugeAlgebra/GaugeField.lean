/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Particles.StandardModel.GaugeAlgebra.Basic
/-!

# The gauge field of the Standard Model

## i. Overview

The gauge field of the Standard Model gives a generator `A_μ(x)` of the gauge algebra
`su(3) ⊕ su(2) ⊕ u(1)` for each spacetime point `x` and Lorentz index `μ`. Its three parts are
the gluon field, the weak isospin field and the hypercharge field. In Lean the generator
`A_μ(x)` is written `A x μ`.

The gauge couplings are absorbed into the gauge field. The weak isospin part of `A_μ` is
`g (W^1_μ σ1 + W^2_μ σ2 + W^3_μ σ3) / 2`. Its hypercharge part is `g' B_μ`. Here `g` and `g'` are
the weak isospin and hypercharge couplings. The fields `W^1_μ, W^2_μ, W^3_μ` and `B_μ` are the
gauge bosons in their usual normalization. The covariant derivative of a field is then
`∂_μ - i T_{A_μ}`. Here `T_{A_μ}` is the action of the generator `A_μ` on that field.

No smoothness is assumed. Gauge fields are added, and multiplied by real numbers, point by point.

## ii. Key results

- `StandardModel.GaugeField` : the gauge field of the Standard Model.

## iii. Table of contents

- A. The gauge field
- B. Sums and multiples of gauge fields

## iv. References

* Michael E. Peskin and Daniel V. Schroeder, An Introduction to Quantum Field Theory,
  Chapter 20, Section 20.2 (the gauge fields `A^a_μ` and `B_μ` of the electroweak theory, and
  their couplings `g` and `g'`). [ref: peskin_schroeder_qft]
* A. Djouadi, The anatomy of electro-weak symmetry breaking. I: The Higgs boson in the Standard
  Model, Section 1.1.1 (the gauge fields `G^a_μ`, `W^a_μ` and `B_μ` of the Standard Model),
  <https://ar5iv.labs.arxiv.org/html/hep-ph/0503172#S1.SS1.SSS1>. [ref: djouadi2008_anatomy]

-/

@[expose] public section

noncomputable section

namespace StandardModel

/-!

## A. The gauge field

-/

/-- The gauge field of the Standard Model. It gives a generator of the gauge algebra
  `su(3) ⊕ su(2) ⊕ u(1)` for each spacetime point and each Lorentz index. The gauge couplings
  are absorbed into it. -/
def GaugeField : Type := SpaceTime → Fin 1 ⊕ Fin 3 → GaugeAlgebra

namespace GaugeField

instance : FunLike GaugeField SpaceTime (Fin 1 ⊕ Fin 3 → GaugeAlgebra) where
  coe A := A
  coe_injective _ _ h := h

/-- Two gauge fields are equal if they give the same generator at every spacetime point and
  Lorentz index. -/
@[ext]
lemma ext {A A' : GaugeField} (h : ∀ x μ, A x μ = A' x μ) : A = A' :=
  DFunLike.ext A A' fun x => funext (h x)

/-!

## B. Sums and multiples of gauge fields

-/

instance : AddCommGroup GaugeField :=
  inferInstanceAs (AddCommGroup (SpaceTime → Fin 1 ⊕ Fin 3 → GaugeAlgebra))

instance : Module ℝ GaugeField :=
  inferInstanceAs (Module ℝ (SpaceTime → Fin 1 ⊕ Fin 3 → GaugeAlgebra))

/-- The zero gauge field gives the zero generator at every spacetime point and Lorentz
  index. -/
@[simp]
lemma zero_apply (x : SpaceTime) (μ : Fin 1 ⊕ Fin 3) : (0 : GaugeField) x μ = 0 := rfl

/-- The sum of two gauge fields gives the sum of their generators at every spacetime point and
  Lorentz index. -/
@[simp]
lemma add_apply (A A' : GaugeField) (x : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (A + A') x μ = A x μ + A' x μ := rfl

/-- A real multiple of a gauge field gives the same multiple of its generator at every
  spacetime point and Lorentz index. -/
@[simp]
lemma smul_apply (r : ℝ) (A : GaugeField) (x : SpaceTime) (μ : Fin 1 ⊕ Fin 3) :
    (r • A) x μ = r • A x μ := rfl

end GaugeField

end StandardModel
