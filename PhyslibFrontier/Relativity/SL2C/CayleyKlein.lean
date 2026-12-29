/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.SL2C.CayleyKlein
/-!

# Cayley–Klein elements as spin rotations

## i. Overview

Physlib's `Lorentz.SL2C.cayleyKlein a b h` is the `SL(2, ℂ)` matrix
`!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a]`, with `starRingEnd ℂ` complex conjugation. Here
`h` says that `normSq a + normSq b = 1`. Its Lorentz transformation is a rotation, and every
rotation arises this way. These matrices are the spin rotations, the
elements of `SU(2)`, the double cover of the rotation group. Physlib proves that they are unitary.
Here we record that they lie in `SU(2)`, where the inverse is the conjugate transpose. We also
record their matrix, so that proofs need not unfold the definition. Conversely, every element of
`SU(2)` is a Cayley–Klein element. So the Lorentz transformation of every spin rotation is a
spatial rotation.

Two of them are used for spin one-half. `cayleyKlein I 0` is `!![I, 0; 0, -I]`, a lift of the
rotation by `π` about the z axis. `cayleyKlein 0 (-1)` is `!![0, 1; -1, 0]`, a lift of the
rotation by `π` about the y axis. Physlib's `cayleyKleinRotation_inr_inr` gives the spatial
rotation matrices `diag(-1, -1, 1)` and `diag(-1, 1, -1)` of the two.

## ii. Key results

- `Lorentz.SL2C.coe_cayleyKlein` : the matrix of a Cayley–Klein element.
- `Lorentz.SL2C.cayleyKlein_mem_specialUnitaryGroup` : a Cayley–Klein element lies in `SU(2)`.
- `Lorentz.SL2C.coe_inv_of_mem_specialUnitaryGroup` : the inverse of an element of `SU(2)` is its
  conjugate transpose.
- `Lorentz.SL2C.exists_cayleyKlein_eq_of_mem_specialUnitaryGroup` : every element of `SU(2)` is
  a Cayley–Klein element.
- `Lorentz.SL2C.toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup` : the Lorentz
  transformation of an element of `SU(2)` is a spatial rotation.

## iii. Table of contents

- A. Cayley–Klein elements in `SU(2)`
- B. Every element of `SU(2)` is a Cayley–Klein element

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 1.1, for `SU(2)` as the double cover of the rotation group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S1.SS1>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups Complex

/-!

## A. Cayley–Klein elements in `SU(2)`

-/

/-- The matrix of the Cayley–Klein element with parameters `a` and `b` is
`!![a, -starRingEnd ℂ b; b, starRingEnd ℂ a]`, with `starRingEnd ℂ` complex conjugation. -/
lemma coe_cayleyKlein (a b : ℂ) (h : normSq a + normSq b = 1) :
    (cayleyKlein a b h).1 = !![a, -(starRingEnd ℂ b); b, starRingEnd ℂ a] := rfl

/-- The matrix of a Cayley–Klein element lies in `SU(2)`, so it is a spin rotation. -/
lemma cayleyKlein_mem_specialUnitaryGroup (a b : ℂ) (h : normSq a + normSq b = 1) :
    (cayleyKlein a b h).1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.mpr
    ⟨cayleyKlein_mem_unitaryGroup a b h, (cayleyKlein a b h).2⟩

open scoped Matrix in
/-- The inverse of an `SL(2, ℂ)` matrix in `SU(2)`, a spin rotation, is its conjugate
transpose. -/
lemma coe_inv_of_mem_specialUnitaryGroup {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) : (A⁻¹).1 = A.1ᴴ := by
  rw [← inverse_coe, ← Matrix.star_eq_conjTranspose]
  exact Matrix.inv_eq_left_inv
    (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1)

/-!

## B. Every element of `SU(2)` is a Cayley–Klein element

-/

/-- Every spin rotation is a Cayley–Klein element. An `SL(2, ℂ)` matrix `A` in `SU(2)` is the
Cayley–Klein element whose parameters are its first column. -/
lemma exists_cayleyKlein_eq_of_mem_specialUnitaryGroup {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    ∃ a b, ∃ h : normSq a + normSq b = 1, cayleyKlein a b h = A := by
  have hU : star A.1 * A.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  have hstar : star A.1 = A.1.adjugate := by
    calc star A.1 = star A.1 * (A.1 * A.1.adjugate) := by
          rw [Matrix.mul_adjugate, A.2, one_smul, Matrix.mul_one]
      _ = A.1.adjugate := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  rw [Matrix.adjugate_fin_two] at hstar
  have e01 := congrFun (congrFun hstar 1) 0
  have e11 := congrFun (congrFun hstar 1) 1
  simp only [Matrix.star_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e01 e11
  have hdet := A.2
  rw [Matrix.det_fin_two] at hdet
  have h01 : A.1 0 1 = -(starRingEnd ℂ (A.1 1 0)) := by
    rw [← star_star (A.1 0 1), e01, star_neg]
    rfl
  have h11 : A.1 1 1 = starRingEnd ℂ (A.1 0 0) := by
    rw [← star_star (A.1 1 1), e11]
    rfl
  have hn : normSq (A.1 0 0) + normSq (A.1 1 0) = 1 := by
    apply ofReal_injective
    rw [ofReal_add, ← mul_conj, ← mul_conj, ofReal_one]
    linear_combination (-h11 * A.1 0 0 + h01 * A.1 1 0) + hdet
  refine ⟨A.1 0 0, A.1 1 0, hn, Subtype.ext ?_⟩
  rw [coe_cayleyKlein, ← h01, ← h11]
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

/-- The Lorentz transformation of a spin rotation, an `SL(2, ℂ)` matrix in `SU(2)`, is a spatial
rotation. -/
lemma toLorentzGroup_mem_rotations_of_mem_specialUnitaryGroup {A : SL(2, ℂ)}
    (hA : A.1 ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    toLorentzGroup A ∈ LorentzGroup.Rotations 3 := by
  obtain ⟨a, b, h, rfl⟩ := exists_cayleyKlein_eq_of_mem_specialUnitaryGroup hA
  exact toLorentzGroup_cayleyKlein_mem_rotations a b h

end SL2C

end Lorentz
