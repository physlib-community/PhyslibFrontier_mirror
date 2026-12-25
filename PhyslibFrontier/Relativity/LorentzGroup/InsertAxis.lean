/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.LorentzGroup.Basic
public import Physlib.Relativity.LorentzGroup.Restricted.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
/-!

# Lorentz transformations that leave a spatial axis unchanged

## i. Overview

A Lorentz transformation of `d` spatial dimensions can act on `d + 1` spatial dimensions. It acts
on time and on all spatial axes but one, the axis `i`, and leaves the axis `i` unchanged. For
example, the Lorentz transformations of time and of the x and z axes act on `3 + 1` dimensional
spacetime and leave the y axis alone.

In this module we define this map, `LorentzGroup.insertAxis i`, from the Lorentz group of `d`
spatial dimensions to that of `d + 1`. It is an injective group homomorphism. It keeps the
determinant and the time-time entry of the matrix. So it maps proper orthochronous
transformations to proper orthochronous transformations, and only those.

Its image is exactly the set of Lorentz transformations that fix the basis vector of the axis `i`.
So the restricted Lorentz transformations fixing that basis vector are the restricted Lorentz
transformations of time and the other `d` spatial axes. This is the little group of a spacelike
four-momentum in Wigner's classification. In `3 + 1` dimensions it is the restricted Lorentz
group of `2 + 1` dimensions, `SO⁺(1, 2)`.

To build the map, we reorder the indices so that the axis `i` comes last, after the time
direction and the other spatial axes. In this order the matrix has two blocks. One is the
Lorentz transformation of `d` spatial dimensions, the other is the number one for the axis `i`.
A few private lemmas about this reordering come first.

## ii. Key results

- `LorentzGroup.insertAxis` : the Lorentz transformation of `d + 1` spatial dimensions acting as a
  given one of `d` spatial dimensions and leaving the axis `i` unchanged.
- `LorentzGroup.insertAxis_val_map_map` : its matrix entries away from the axis `i`.
- `LorentzGroup.insertAxis_injective` : different Lorentz transformations stay different.
- `LorentzGroup.insertAxis_mem_restricted_iff` : it is proper and orthochronous exactly when the
  original transformation is.
- `LorentzGroup.mem_range_insertAxis_iff` : a Lorentz transformation of `d + 1` spatial
  dimensions comes from one of `d` spatial dimensions exactly when it fixes the basis vector of
  the axis `i`.
- `LorentzGroup.map_insertAxis_restricted` : the restricted Lorentz transformations fixing that
  basis vector are those of time and the other spatial axes.

## iii. Table of contents

- A. Reordering the indices
- B. Lorentz transformations leaving an axis unchanged
- C. Proper and orthochronous transformations
- D. The stabilizer of a spatial basis vector

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, the stabilizer of a spacelike momentum.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part D, p. 192. The little group of a spacelike four-momentum is the
  homogeneous Lorentz group of `2 + 1` dimensions.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/192>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace LorentzGroup

open Matrix minkowskiMatrix

variable {d : ℕ}

/-!

## A. Reordering the indices

-/

/-- The reordering of the indices of `d + 1` spatial dimensions that puts the axis `i` last, after
the time direction and the other spatial axes, in their order. -/
local notation "𝓔[" i "]" => Equiv.trans (Equiv.sumCongr (Equiv.refl (Fin 1))
  (Equiv.trans (finSuccEquiv' i)
    (Equiv.optionEquivSumPUnit (Fin _) : Option (Fin _) ≃ Fin _ ⊕ Unit)))
    (Equiv.symm (Equiv.sumAssoc (Fin 1) (Fin _) Unit))

/-- The reordering puts the axis `i` in the last place. -/
private lemma sumAssoc_finSuccEquiv'_inr_self (i : Fin (d + 1)) :
    𝓔[i] (Sum.inr i) = Sum.inr PUnit.unit := by
  simp [finSuccEquiv'_at]

/-- The reordering keeps the other spatial axes, in their order. -/
private lemma sumAssoc_finSuccEquiv'_inr_succAbove (i : Fin (d + 1)) (j : Fin d) :
    𝓔[i] (Sum.inr (i.succAbove j)) = Sum.inl (Sum.inr j) := by
  simp [finSuccEquiv'_succAbove]

/-- After the reordering, the Minkowski metric of `d + 1` spatial dimensions has two blocks. One
is the Minkowski metric of `d` spatial dimensions, the other is `-1` for the axis `i`. -/
private lemma minkowskiMatrix_eq_submatrix (i : Fin (d + 1)) :
    @minkowskiMatrix (d + 1) =
      (fromBlocks (@minkowskiMatrix d) 0 0 (-1)).submatrix 𝓔[i] 𝓔[i] := by
  have h1 : -(1 : Matrix Unit Unit ℝ) = diagonal (fun _ => -1) := by
    rw [← diagonal_one, diagonal_neg]
  rw [as_diagonal, as_diagonal, h1, fromBlocks_diagonal, submatrix_diagonal_equiv]
  congr 1
  funext μ
  rcases μ with a | j
  · rfl
  · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩
    · simp only [Function.comp_apply, sumAssoc_finSuccEquiv'_inr_self]; rfl
    · simp only [Function.comp_apply, sumAssoc_finSuccEquiv'_inr_succAbove]; rfl

/-- The dual of a block matrix of this form, the metric-weighted transpose, has the same form. -/
private lemma dual_submatrix_fromBlocks (i : Fin (d + 1))
    (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    dual ((fromBlocks A 0 0 1).submatrix 𝓔[i] 𝓔[i]) =
      (fromBlocks (dual A) 0 0 1).submatrix 𝓔[i] 𝓔[i] := by
  rw [dual, minkowskiMatrix_eq_submatrix i, transpose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [dual]

/-- A block matrix of this form is a Lorentz transformation of `d + 1` spatial dimensions exactly
when its block of `d` spatial dimensions is a Lorentz transformation. -/
private lemma submatrix_fromBlocks_mem_iff (i : Fin (d + 1))
    (A : Matrix (Fin 1 ⊕ Fin d) (Fin 1 ⊕ Fin d) ℝ) :
    (fromBlocks A 0 0 1).submatrix 𝓔[i] 𝓔[i] ∈ LorentzGroup (d + 1) ↔ A ∈ LorentzGroup d := by
  rw [mem_iff_self_mul_dual, mem_iff_self_mul_dual, dual_submatrix_fromBlocks,
    submatrix_mul_equiv, fromBlocks_multiply, ← submatrix_one_equiv 𝓔[i]]
  simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one, zero_add]
  constructor
  · intro h
    have h' := congrArg (fun M => (M.submatrix (𝓔[i]).symm (𝓔[i]).symm)) h
    simp only [submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id] at h'
    rw [← fromBlocks_one] at h'
    exact (fromBlocks_inj.mp h').1
  · intro h
    rw [h, fromBlocks_one]

/-!

## B. Lorentz transformations leaving an axis unchanged

-/

/-- The Lorentz transformation of `d + 1` spatial dimensions that acts as the Lorentz
transformation `Λ` on time and on the spatial axes other than the axis `i`, and leaves the axis
`i` unchanged. The other axes keep their order. In `3 + 1` dimensions, with `i` the y axis, these
are the Lorentz transformations of time and of the x and z axes. -/
@[no_expose]
def insertAxis (i : Fin (d + 1)) : LorentzGroup d →* LorentzGroup (d + 1) where
  toFun Λ := ⟨(fromBlocks Λ.1 0 0 1).submatrix 𝓔[i] 𝓔[i],
    (submatrix_fromBlocks_mem_iff i Λ.1).2 Λ.2⟩
  map_one' := Subtype.ext (by
    dsimp only
    rw [lorentzGroupIsGroup_one_coe, lorentzGroupIsGroup_one_coe, fromBlocks_one,
      submatrix_one_equiv])
  map_mul' Λ Λ' := Subtype.ext (by
    dsimp only
    rw [lorentzGroupIsGroup_mul_coe, lorentzGroupIsGroup_mul_coe, submatrix_mul_equiv,
      fromBlocks_multiply]
    simp only [Matrix.mul_zero, add_zero, Matrix.zero_mul, Matrix.mul_one, zero_add])

/-- The matrix of the Lorentz transformation that leaves the axis `i` unchanged, in blocks. -/
private lemma coe_insertAxis (i : Fin (d + 1)) (Λ : LorentzGroup d) :
    (insertAxis i Λ).1 = (fromBlocks Λ.1 0 0 1).submatrix 𝓔[i] 𝓔[i] := rfl

/-- The column of the axis `i` of the transformation leaving that axis unchanged is the same column
of the identity matrix. -/
lemma insertAxis_val_apply_inr_self (i : Fin (d + 1)) (Λ : LorentzGroup d)
    (μ : Fin 1 ⊕ Fin (d + 1)) :
    (insertAxis i Λ).1 μ (Sum.inr i) = if Sum.inr i = μ then 1 else 0 := by
  rw [coe_insertAxis, submatrix_apply, sumAssoc_finSuccEquiv'_inr_self]
  rcases μ with a | j
  · simp
  · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp

/-- The row of the axis `i` of the transformation leaving that axis unchanged is the same row of the
identity matrix. -/
lemma insertAxis_val_inr_self_apply (i : Fin (d + 1)) (Λ : LorentzGroup d)
    (ν : Fin 1 ⊕ Fin (d + 1)) :
    (insertAxis i Λ).1 (Sum.inr i) ν = if Sum.inr i = ν then 1 else 0 := by
  rw [coe_insertAxis, submatrix_apply, sumAssoc_finSuccEquiv'_inr_self]
  rcases ν with a | j
  · simp
  · rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k, rfl⟩ <;> simp

/-- Away from the axis `i`, the transformation leaving that axis unchanged has the entries of the
original Lorentz transformation `Λ`. Here `i.succAbove` sends each of the other `d` spatial axes
to its place among the `d + 1` axes. -/
lemma insertAxis_val_map_map (i : Fin (d + 1)) (Λ : LorentzGroup d)
    (μ ν : Fin 1 ⊕ Fin d) :
    (insertAxis i Λ).1 (Sum.map id i.succAbove μ) (Sum.map id i.succAbove ν) = Λ.1 μ ν := by
  rcases μ with a | j <;> rcases ν with b | k <;>
    simp [coe_insertAxis]

/-- Different Lorentz transformations of `d` spatial dimensions give different transformations of
`d + 1` spatial dimensions. -/
lemma insertAxis_injective (i : Fin (d + 1)) : Function.Injective (insertAxis i) := by
  intro Λ Λ' h
  ext μ ν
  rw [← insertAxis_val_map_map i Λ, h, insertAxis_val_map_map]

/-!

## C. Proper and orthochronous transformations

-/

/-- Leaving the axis `i` unchanged keeps the determinant of the Lorentz transformation `Λ`. -/
lemma det_insertAxis (i : Fin (d + 1)) (Λ : LorentzGroup d) :
    (insertAxis i Λ).1.det = Λ.1.det := by
  rw [coe_insertAxis, det_submatrix_equiv_self, det_fromBlocks_zero₂₁, det_one, mul_one]

/-- The transformation leaving the axis `i` unchanged is proper exactly when the Lorentz
transformation `Λ` is. -/
lemma isProper_insertAxis_iff (i : Fin (d + 1)) (Λ : LorentzGroup d) :
    IsProper (insertAxis i Λ) ↔ IsProper Λ := by
  rw [IsProper, IsProper, det_insertAxis]

/-- The transformation leaving the axis `i` unchanged keeps the direction of time exactly when the
Lorentz transformation `Λ` does. -/
lemma isOrthochronous_insertAxis_iff (i : Fin (d + 1)) (Λ : LorentzGroup d) :
    IsOrthochronous (insertAxis i Λ) ↔ IsOrthochronous Λ := by
  rw [IsOrthochronous, IsOrthochronous, ← insertAxis_val_map_map i Λ (Sum.inl 0) (Sum.inl 0),
    Sum.map_inl, id]

/-- The transformation leaving the axis `i` unchanged is proper and orthochronous exactly when the
Lorentz transformation `Λ` is. -/
lemma insertAxis_mem_restricted_iff (i : Fin (d + 1)) (Λ : LorentzGroup d) :
    insertAxis i Λ ∈ restricted (d + 1) ↔ Λ ∈ restricted d := by
  exact and_congr (isProper_insertAxis_iff i Λ) (isOrthochronous_insertAxis_iff i Λ)

/-!

## D. The stabilizer of a spatial basis vector

-/

open Lorentz.Vector

/-- The transformation leaving the axis `i` unchanged fixes the basis vector of that axis. -/
lemma insertAxis_smul_basis_inr_self (i : Fin (d + 1)) (Λ : LorentzGroup d) :
    insertAxis i Λ • basis (Sum.inr i) = basis (Sum.inr i) := by
  exact (smul_basis_eq_basis_iff _ _).2 (insertAxis_val_apply_inr_self i Λ)

/-- Every Lorentz transformation of `d + 1` spatial dimensions that fixes the basis vector of the
spatial axis `i` acts only on time and on the other spatial axes. -/
lemma exists_insertAxis_eq_of_smul_basis_inr_self (i : Fin (d + 1)) (Λ : LorentzGroup (d + 1))
    (h : Λ • basis (Sum.inr i) = basis (Sum.inr i)) : ∃ Λ', insertAxis i Λ' = Λ := by
  have hcol := (smul_basis_eq_basis_iff (Sum.inr i) Λ).1 h
  have hrow := val_apply_eq_of_smul_basis_eq (Sum.inr i) Λ h
  set E := 𝓔[i] with hE
  set M := (Λ.1.submatrix E.symm E.symm).toBlocks₁₁ with hM
  have hEi : E.symm (Sum.inr ()) = Sum.inr i := by
    rw [Equiv.symm_apply_eq, hE, sumAssoc_finSuccEquiv'_inr_self]
  have hne (a : Fin 1 ⊕ Fin d) : Sum.inr i ≠ E.symm (Sum.inl a) := by
    rw [← hEi]
    exact fun h' => Sum.inr_ne_inl (E.symm.injective h')
  have hblocks : fromBlocks M 0 0 1 = Λ.1.submatrix E.symm E.symm := by
    rw [← fromBlocks_toBlocks (Λ.1.submatrix E.symm E.symm)]
    refine fromBlocks_inj.2 ⟨rfl, ?_, ?_, ?_⟩
    · ext a u
      rw [toBlocks₁₂, of_apply, submatrix_apply, hEi, hcol]
      simp only [hne a, ↓reduceIte, Matrix.zero_apply]
    · ext u b
      rw [toBlocks₂₁, of_apply, submatrix_apply, hEi, hrow]
      simp only [hne b, ↓reduceIte, Matrix.zero_apply]
    · ext u u'
      rw [toBlocks₂₂, of_apply, submatrix_apply, hEi, hcol, Subsingleton.elim u u',
        one_apply_eq]
      simp only [↓reduceIte]
  have hΛ : Λ.1 = (fromBlocks M 0 0 1).submatrix E E := by
    rw [hblocks, submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]
  exact ⟨⟨M, (submatrix_fromBlocks_mem_iff i M).1 (hΛ ▸ Λ.2)⟩, Subtype.ext hΛ.symm⟩

/-- A Lorentz transformation of `d + 1` spatial dimensions leaves the axis `i` unchanged, acting
only on time and the other axes, exactly when it fixes the basis vector of that axis. -/
lemma mem_range_insertAxis_iff (i : Fin (d + 1)) (Λ : LorentzGroup (d + 1)) :
    Λ ∈ (insertAxis i).range ↔ Λ • basis (Sum.inr i) = basis (Sum.inr i) := by
  refine ⟨?_, exists_insertAxis_eq_of_smul_basis_inr_self i Λ⟩
  rintro ⟨Λ', rfl⟩
  exact insertAxis_smul_basis_inr_self i Λ'

/-- The restricted Lorentz transformations of `d + 1` spatial dimensions fixing the basis vector of
the axis `i` are the restricted Lorentz transformations of time and the other `d` spatial axes.
This is the little group of a spacelike four-momentum along the axis `i`. In `3 + 1` dimensions it
is given in Wigner, 1939, section 6, part D. -/
lemma map_insertAxis_restricted (i : Fin (d + 1)) :
    (restricted d).map (insertAxis i) =
      (MulAction.stabilizer (restricted (d + 1)) (basis (Sum.inr i))).map
        (restricted (d + 1)).subtype := by
  ext Λ
  simp only [Subgroup.mem_map]
  constructor
  · rintro ⟨Λ', hΛ', rfl⟩
    exact ⟨⟨insertAxis i Λ', (insertAxis_mem_restricted_iff i Λ').2 hΛ'⟩,
      insertAxis_smul_basis_inr_self i Λ', rfl⟩
  · rintro ⟨Λ', hΛ', rfl⟩
    obtain ⟨Λ'', h⟩ := exists_insertAxis_eq_of_smul_basis_inr_self i Λ'.1 hΛ'
    exact ⟨Λ'', (insertAxis_mem_restricted_iff i Λ'').1 (h ▸ Λ'.2), h⟩

end LorentzGroup
