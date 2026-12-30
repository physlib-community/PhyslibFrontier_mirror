/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.ComplexTensor.Vector.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.Basic
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
/-!

# Real Lorentz vectors as complex Lorentz vectors

## i. Overview

Analytic continuation in the four-momenta of a scattering process replaces real four-momenta by
complex ones. The real four-momenta are then the complex ones with real components. In this module
we regard a real Lorentz vector `p : Vector 3` as the complex Lorentz vector `ofReal p` with the
same components.

Physlib has this map for `ContrMod 3`, its other type of real Lorentz vectors, under the name
`inclCongrRealLorentz`. We show that the two maps agree.

## ii. Key results

- `Lorentz.ComplexVector.ofReal` : a real Lorentz vector as a complex one.
- `Lorentz.ComplexVector.ofReal_injective` : different real vectors give different complex vectors.
- `Lorentz.ComplexVector.ofReal_eq_inclCongrRealLorentz` : the agreement with Physlib's map.

## iii. Table of contents

- A. Real vectors as complex vectors

## iv. References

There are no known references for the material in this module.

-/

@[expose] public section

namespace Lorentz

namespace ComplexVector

lemma neg_val_apply (p : ComplexVector) (μ : Fin 1 ⊕ Fin 3) : (-p).val μ = -p.val μ := rfl

/-!

## A. Real vectors as complex vectors

-/

/-- A real Lorentz vector regarded as a complex Lorentz vector with the same components. -/
noncomputable def ofReal : Vector 3 →ₛₗ[Complex.ofRealHom] ComplexVector where
  toFun p := ⟨fun μ => p μ⟩
  map_add' p q := ComplexVector.ext _ _ (funext fun μ => Complex.ofReal_add (p μ) (q μ))
  map_smul' r p := ComplexVector.ext _ _ (funext fun μ => Complex.ofReal_mul r (p μ))

/-- The components of a real Lorentz vector do not change when it is regarded as a complex one. -/
@[simp]
lemma ofReal_val (p : Vector 3) (μ : Fin 1 ⊕ Fin 3) : (ofReal p).val μ = p μ := rfl

/-- Two real Lorentz vectors are equal if they are equal as complex Lorentz vectors. -/
lemma ofReal_injective : Function.Injective ofReal := fun p q h =>
  Vector.ext_of_apply fun μ => Complex.ofReal_injective (by rw [← ofReal_val, h, ofReal_val])

/-- Physlib's map `inclCongrRealLorentz` gives the same complex Lorentz vector for the same real
components. -/
lemma ofReal_eq_inclCongrRealLorentz (p : Vector 3) :
    ofReal p = inclCongrRealLorentz ⟨p.val⟩ := rfl

lemma lorentzGroupRep_eq_sum (Λ : LorentzGroup 3) (p : ComplexVector) (μ : Fin 1 ⊕ Fin 3) :
    (lorentzGroupRep Λ p).val μ = ∑ ν, (Λ.val μ ν : ℂ) * p.val ν := rfl

/-- The complex representation agrees with the ordinary Lorentz action on real momenta. -/
@[simp]
lemma lorentzGroupRep_ofReal (Λ : LorentzGroup 3) (v : Vector 3) :
    lorentzGroupRep Λ (ofReal v) = ofReal (Λ • v) := by
  apply ComplexVector.ext
  funext μ
  simp [lorentzGroupRep_eq_sum, Vector.smul_eq_sum]

end ComplexVector

end Lorentz
