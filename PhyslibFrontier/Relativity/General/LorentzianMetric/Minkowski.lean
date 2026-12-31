/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.Relativity.Causality.CausallyFollows
public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.InteriorFutureLightCone
public import PhyslibFrontier.Relativity.General.LorentzianMetric.CausalCone
/-!

# The Minkowski metric

## i. Overview

Flat spacetime is the simplest example of a Lorentzian metric. Its events are the points of
Physlib's `SpaceTime d`, and at every event the scalar product of two tangent vectors `v` and `w`
is `-⟪v, w⟫ₘ`. Here `⟪v, w⟫ₘ` is Physlib's Minkowski product, of signature `(+, -, ..., -)`. The
minus sign gives the signature `(-, +, ..., +)` of `LorentzianMetric`. The observer at rest, with
velocity `basis (Sum.inl 0)`, shows that the signature is right.

The causal character of a tangent vector for this metric is the one Physlib gives it by
`causalCharacter`. Physlib calls the zero vector light-like, while here it is spacelike and not
null, following Steinbauer. Apart from this the two agree. The time cone of the observer at rest is
Physlib's interior of the future light cone, and its causal cone is Physlib's causal future of the
origin without the origin itself.

The scalar product is the same at every event, so it is smooth, and the Minkowski metric is a
Lorentzian metric of class `C^n` for every `n`.

## ii. Key results

- `LorentzianMetric.minkowski` : the Minkowski metric on `SpaceTime d`.
- `LorentzianMetric.minkowski_isTimelike_iff` : timelike vectors are Physlib's time-like vectors.
- `LorentzianMetric.minkowski_isNull_iff` : null vectors are Physlib's nonzero light-like vectors.
- `LorentzianMetric.minkowski_isSpacelike_iff` : spacelike vectors are Physlib's space-like vectors
  and the zero vector.
- `LorentzianMetric.minkowski_mem_timeCone_iff` : the time cone of the observer at rest is the
  interior of the future light cone.
- `LorentzianMetric.minkowski_mem_causalCone_iff` : the causal cone of the observer at rest is the
  causal future of the origin, without the origin.

## iii. Table of contents

- A. The Minkowski metric
- B. Causal character
- C. The cones of the observer at rest

## iv. References

* R. Steinbauer, The singularity theorems of General Relativity and their low regularity
  extensions, Section 2.1 (Lorentzian metrics and the causal character of vectors),
  <https://ar5iv.labs.arxiv.org/html/2206.05939#S2.SS1>. [ref: steinbauer2022singularity]
* B. O'Neill, Semi-Riemannian Geometry with Applications to Relativity, Chapter 5 (Lorentz vector
  spaces and the causal character of vectors). [ref: oneill1983semi]

-/

@[expose] public section

open Bundle Lorentz Lorentz.Vector

open scoped Manifold ContDiff

namespace GeneralRelativity

namespace LorentzianMetric

variable {d : ℕ} {n : WithTop ℕ∞}

/-!

## A. The Minkowski metric

-/

set_option backward.isDefEq.respectTransparency false in
variable (d n) in
/-- The Minkowski metric of flat spacetime `SpaceTime d`, of class `C^n` for every `n`. The scalar
product of two tangent vectors is minus their Minkowski product `⟪v, w⟫ₘ`, which has the
signature `(+, -, ..., -)`. -/
noncomputable def minkowski : LorentzianMetric 𝓘(ℝ, SpaceTime d) n (SpaceTime d) where
  inner _ := -minkowskiProduct
  inner_comm' _ v w := congrArg Neg.neg (minkowskiProduct_symm v w)
  exists_inner_self_neg _ := by
    have h (w : SpaceTime d) (hw : ⟪basis (Sum.inl 0), w⟫ₘ = 0) (hw0 : w ≠ 0) : ⟪w, w⟫ₘ < 0 := by
      rw [minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0, one_mul] at hw
      have hs : w.spatialPart ≠ 0 := fun hs ↦ hw0 (eq_zero_of_timeComponent_of_spatialPart hw hs)
      rw [minkowskiProduct_self_eq_sq_sub, timeComponent, hw]
      have := norm_pos_iff.mpr hs
      nlinarith
    exact ⟨basis (Sum.inl 0), neg_lt_zero.mpr (by simp),
      fun w hw hw0 ↦ neg_pos.mpr (h w (neg_eq_zero.mp hw) hw0)⟩
  contMDiff x := by
    rw [contMDiffAt_section_iff]
    convert! contMDiffAt_const (c := (-minkowskiProduct : SpaceTime d →L[ℝ] SpaceTime d →L[ℝ] ℝ))
    ext v w
    simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates, TangentSpace]

/-- The scalar product of the Minkowski metric is minus the Minkowski product. -/
@[simp]
lemma minkowski_inner_apply (x v w : SpaceTime d) : (minkowski d n).inner x v w = -⟪v, w⟫ₘ := rfl

/-!

## B. Causal character

-/

variable {x : SpaceTime d} {v : SpaceTime d}

/-- A tangent vector of flat spacetime is timelike exactly when its Minkowski product with itself
is positive. -/
lemma minkowski_isTimelike_iff_minkowskiProduct_pos :
    (minkowski d n).IsTimelike (x := x) v ↔ 0 < ⟪v, v⟫ₘ :=
  neg_lt_zero

/-- A tangent vector of flat spacetime is timelike exactly when Physlib calls it time-like. -/
lemma minkowski_isTimelike_iff :
    (minkowski d n).IsTimelike (x := x) v ↔ causalCharacter v = .timeLike :=
  minkowski_isTimelike_iff_minkowskiProduct_pos.trans (timeLike_iff_norm_sq_pos v).symm

/-- A tangent vector of flat spacetime is null exactly when it is nonzero and Physlib calls it
light-like. -/
lemma minkowski_isNull_iff :
    (minkowski d n).IsNull (x := x) v ↔ v ≠ 0 ∧ causalCharacter v = .lightLike :=
  and_congr Iff.rfl (neg_eq_zero.trans (lightLike_iff_norm_sq_zero v).symm)

/-- A tangent vector of flat spacetime is spacelike exactly when Physlib calls it space-like or it
is zero. -/
lemma minkowski_isSpacelike_iff :
    (minkowski d n).IsSpacelike (x := x) v ↔ causalCharacter v = .spaceLike ∨ v = 0 :=
  or_congr (neg_pos.trans (spaceLike_iff_norm_sq_neg v).symm) Iff.rfl

/-- A tangent vector of flat spacetime is causal exactly when it is nonzero and its Minkowski
product with itself is not negative. -/
lemma minkowski_isCausal_iff_ne_zero_and_minkowskiProduct_nonneg :
    (minkowski d n).IsCausal (x := x) v ↔ v ≠ 0 ∧ 0 ≤ ⟪v, v⟫ₘ :=
  isCausal_iff_ne_zero_and_inner_self_nonpos.trans (and_congr Iff.rfl neg_nonpos)

/-- A tangent vector of flat spacetime is causal exactly when it is nonzero and Physlib does not
call it space-like. -/
lemma minkowski_isCausal_iff :
    (minkowski d n).IsCausal (x := x) v ↔ v ≠ 0 ∧ causalCharacter v ≠ .spaceLike := by
  rw [minkowski_isCausal_iff_ne_zero_and_minkowskiProduct_nonneg, ne_eq (causalCharacter v),
    spaceLike_iff_norm_sq_neg, not_lt]

/-!

## C. The cones of the observer at rest

-/

/-- The velocity of the observer at rest in flat spacetime is timelike. -/
lemma minkowski_isTimelike_basis :
    (minkowski d n).IsTimelike (x := x) (basis (Sum.inl 0)) :=
  minkowski_isTimelike_iff_minkowskiProduct_pos.mpr (by simp)

/-- A tangent vector of flat spacetime has a negative scalar product with the velocity of the
observer at rest exactly when its time component is positive. -/
lemma minkowski_inner_basis_neg_iff :
    (minkowski d n).inner x (basis (Sum.inl 0)) v < 0 ↔ 0 < v.timeComponent := by
  rw [minkowski_inner_apply, neg_lt_zero, minkowskiProduct_basis_left,
    minkowskiMatrix.inl_0_inl_0, one_mul]

/-- A tangent vector of flat spacetime has a positive scalar product with the velocity of the
observer at rest exactly when its time component is negative. -/
lemma minkowski_inner_basis_pos_iff :
    0 < (minkowski d n).inner x (basis (Sum.inl 0)) v ↔ v.timeComponent < 0 := by
  rw [minkowski_inner_apply, neg_pos, minkowskiProduct_basis_left, minkowskiMatrix.inl_0_inl_0,
    one_mul]

/-- The time cone of the observer at rest in flat spacetime is the interior of the future light
cone. -/
lemma minkowski_mem_timeCone_iff :
    v ∈ (minkowski d n).timeCone (x := x) (basis (Sum.inl 0)) ↔
      v ∈ interiorFutureLightCone 0 := by
  rw [mem_interiorFutureLightCone_iff, sub_zero]
  exact and_congr minkowski_isTimelike_iff_minkowskiProduct_pos minkowski_inner_basis_neg_iff

/-- The causal cone of the observer at rest in flat spacetime is the causal future of the origin,
without the origin. -/
lemma minkowski_mem_causalCone_iff :
    v ∈ (minkowski d n).causalCone (x := x) (basis (Sum.inl 0)) ↔
      v ≠ 0 ∧ causallyFollows 0 v := by
  refine (and_congr minkowski_isCausal_iff_ne_zero_and_minkowskiProduct_nonneg
    minkowski_inner_basis_neg_iff).trans ?_
  rw [causallyFollows_zero_iff]
  refine ⟨fun h ↦ ⟨h.1.1, h.1.2, h.2.le⟩, fun h ↦ ⟨⟨h.1, h.2.1⟩, h.2.2.lt_of_ne fun ht ↦ h.1 ?_⟩⟩
  have hp := h.2.1
  rw [minkowskiProduct_self_eq_sq_sub, ← ht] at hp
  exact eq_zero_of_timeComponent_of_spatialPart ht.symm
    (norm_eq_zero.mp (by nlinarith [norm_nonneg v.spatialPart]))

end LorentzianMetric

end GeneralRelativity
