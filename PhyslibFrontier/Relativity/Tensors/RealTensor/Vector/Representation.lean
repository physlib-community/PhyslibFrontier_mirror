/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Tensors.RealTensor.Vector.Representation
public import Physlib.Relativity.Tensors.RealTensor.Vector.Tensorial
/-!

# The representation of the Lorentz group on Lorentz vectors

## i. Overview

Physlib describes the action of the Lorentz group on Lorentz vectors in two ways. One is the
linear representation `Lorentz.Vector.rep`, the form Mathlib's representation theory works with.
The other is the action `Λ • v` that comes from the tensor structure. In this module we show that
the two agree, so that results about representations built from `Lorentz.Vector.rep` can be
stated with the familiar action `Λ • v`.

We also relate the action to determinants. The determinant of the linear map `rep Λ` is the
determinant of the matrix of `Λ`. It is `1` for proper transformations and `-1` for improper ones,
such as parity. So transforming four Lorentz vectors by `Λ` multiplies the determinant of their
components by the determinant of `Λ`. This is how the Levi-Civita symbol, and quantities built
from it such as the Pauli–Lubanski vector, pick up a sign under improper transformations.

## ii. Key results

- `Lorentz.Vector.rep_apply_eq_smul` : the representation acts on a Lorentz vector as the Lorentz
  transformation does.
- `Lorentz.Vector.sum_ofReal_mul_ofReal_eq_ofReal_smul_apply` : the components of a Lorentz
  transform, as complex numbers.
- `Lorentz.Vector.lorentzGroup_smul_basis_apply` : the Lorentz transform of a basis vector is a
  column of the Lorentz matrix.
- `Lorentz.Vector.det_rep` : the determinant of the representation is the determinant of the
  Lorentz matrix.
- `Lorentz.Vector.basis_det_lorentzGroup_smul` : transforming four Lorentz vectors multiplies the
  determinant of their components by the determinant of the Lorentz matrix.

## iii. Table of contents

- A. The representation and the action
- B. Determinants

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1 (proper Lorentz transformations have determinant `1`).
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]
* Wikipedia contributors, Determinant, section Determinant of an endomorphism (the determinant
  of a linear map, and how it rescales the determinant of `n` vectors).
  <https://en.wikipedia.org/wiki/Determinant#Determinant_of_an_endomorphism>.
  [ref: wikipedia_determinant]

-/

@[expose] public section

namespace Lorentz

namespace Vector

variable {d : ℕ}

/-!

## A. The representation and the action

-/

/-- The representation `rep` of the Lorentz group sends a Lorentz vector `v` to its Lorentz
transform `Λ • v`. -/
lemma rep_apply_eq_smul (Λ : LorentzGroup d) (v : Vector d) : rep Λ v = Λ • v := by
  ext μ
  rw [smul_eq_mulVec]
  exact congrFun (rep_apply_eq_mulVec d Λ v) μ

/-- The Lorentz transform `Λ • v` has the component `μ` given by the sum over `ν` of the entries
`Λ μ ν` times the components `v ν`. This states it for the components taken as complex numbers, as
needed for complex combinations of Lorentz vectors such as complex polarizations. -/
lemma sum_ofReal_mul_ofReal_eq_ofReal_smul_apply (Λ : LorentzGroup d) (v : Vector d)
    (μ : Fin 1 ⊕ Fin d) :
    ∑ ν, ((Λ.1 μ ν : ℝ) : ℂ) * ((v ν : ℝ) : ℂ) = (((Λ • v) μ : ℝ) : ℂ) := by
  rw [smul_eq_sum]
  push_cast
  rfl

/-- The Lorentz transform `Λ • basis ν` of the basis vector along the coordinate `ν` is the column
`ν` of the matrix of `Λ`. Its component `μ` is the entry `Λ μ ν`. -/
lemma lorentzGroup_smul_basis_apply (Λ : LorentzGroup d) (μ ν : Fin 1 ⊕ Fin d) :
    (Λ • basis ν) μ = Λ.1 μ ν := by
  simp [smul_eq_sum, basis_apply]

/-!

## B. Determinants

-/

/-- The determinant of the linear map by which a Lorentz transformation `Λ` acts on Lorentz
vectors is the determinant of the matrix of `Λ`. It is `1` for proper transformations and `-1`
for improper ones. -/
lemma det_rep (Λ : LorentzGroup d) : LinearMap.det (rep Λ) = Λ.1.det := by
  rw [← LinearMap.det_toMatrix basis]
  congr 1
  ext μ ν
  rw [LinearMap.toMatrix_apply, basis_repr_apply, rep_apply_eq_smul, smul_eq_sum]
  simp

/-- Transforming a family of Lorentz vectors by a Lorentz transformation `Λ` multiplies the
determinant of their components by the determinant of the matrix of `Λ`. The family has one
vector for each spacetime index, so the components form a square matrix. For proper `Λ` the
determinant is unchanged, and for improper `Λ` it changes sign. -/
lemma basis_det_lorentzGroup_smul (Λ : LorentzGroup d) (f : Fin 1 ⊕ Fin d → Vector d) :
    basis.det (fun μ => Λ • f μ) = Λ.1.det * basis.det f := by
  rw [← det_rep, ← Module.Basis.det_comp]
  congr 1
  funext μ
  exact (rep_apply_eq_smul Λ (f μ)).symm

end Vector

end Lorentz
