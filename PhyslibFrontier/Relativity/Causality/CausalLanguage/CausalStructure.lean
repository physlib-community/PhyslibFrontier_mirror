/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Physlib.SpaceAndTime.SpaceTime.Basic
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.CausalTheory
public import PhyslibFrontier.Relativity.Causality.CausalLanguage.NullHyperplane
public import PhyslibFrontier.Relativity.Causality.CausallyRelated
import PhyslibFrontier.Mathematics.ForMathlib.Real.AddMonoidHom
/-!

# The causal structure of Minkowski spacetime

## i. Overview

In this module we interpret the causal language in Physlib's Minkowski spacetime, `SpaceTime d`.
The primitive statement "`q` is in the causal future of `p`" is interpreted as `causallyFollows`.

The light cone and the chronological future are defined in the causal language from the causal
order alone. We show that in Minkowski spacetime they are the usual ones. These are given by the
sign of the Minkowski product together with the direction of time. The null hyperplane of a light
ray is also defined from the causal order alone. We show that it consists of exactly the events `x`
for which the vector from an event of the ray to `x` is orthogonal to the ray.

We then show that Minkowski spacetime satisfies the axioms of `causalTheory`. So everything derived
from these axioms holds in Minkowski spacetime.

These results need at least one dimension of space, so they are stated for `SpaceTime (d + 1)`.
Without space there are no light signals, and any two events are causally related.

We then connect the causal language to Physlib's `LorentzGroup`. Translations and orthochronous
Lorentz transformations preserve the truth of every causal statement. These symmetries express the
homogeneity of spacetime and the principle of relativity.

Next we look at an arbitrary bijection of Minkowski spacetime which preserves cause and effect.
In the causal language it is an isomorphism from Minkowski spacetime to itself. It preserves light
cones, chronological futures, and whether a vector is orthogonal to a light signal. If it also fixes
the origin, it has two more properties. It keeps parallel light rays parallel. It also maps a sum of
multiples of two non-parallel future-directed lightlike vectors to the sum of the images of these
multiples. We do not assume that the bijection is linear or continuous.

Suppose that such a bijection is a Lorentz transformation, followed by a dilation by a positive
factor and a translation. Then the Lorentz transformation is orthochronous, because cause comes
before effect.

Finally, with at least two dimensions of space, we show that an automorphism which fixes the
origin is linear. Take a nonzero future-directed lightlike vector `w`. The automorphism maps the
null hyperplanes of the light rays along `w` to those along the image of `w`, and rescales their
spacing by a positive factor. This factor is the same for all `w`. So the automorphism multiplies
all Minkowski products by the same positive constant, and it is an orthochronous Lorentz
transformation followed by a dilation. These are the steps of the theorem of Alexandrov and Zeeman,
`SpaceTime.alexandrov_zeeman_theorem` in
`PhyslibFrontier.Relativity.Causality.CausalLanguage.DilationLorentzTranslation`.

## ii. Key results

- `SpaceTime.causalStructure` : the causal language interpreted in Minkowski spacetime.
- `SpaceTime.futureLightCone_eq`, `SpaceTime.chronologicalFuture_eq` : the light cone and the
  chronological future of the causal language are the usual ones.
- `SpaceTime.mem_nullHyperplane_iff` : the null hyperplane of the light ray through `p` and `q`,
  where a light signal goes from `p` to a different event `q`, consists of exactly the events `x`
  for which the vector from `p` to `x` is orthogonal to the ray.
- `SpaceTime.model_causalTheory` : Minkowski spacetime satisfies the causal axioms.
- `SpaceTime.realize_add_right_iff`, `SpaceTime.realize_lorentzGroup_smul_iff` : translations and
  orthochronous Lorentz transformations preserve every causal statement.
- `SpaceTime.minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff` : every automorphism of the
  causal order preserves orthogonality to light signals.
- `SpaceTime.exists_map_add_smul_sub_map_eq_smul` : every automorphism of the causal order which
  fixes the origin keeps parallel light rays parallel.
- `SpaceTime.map_smul_add_smul` : every automorphism of the causal order which fixes the origin is
  additive for multiples of two non-parallel future-directed lightlike vectors.
- `SpaceTime.isOrthochronous_of_forall_map_eq_smul_smul_add` : if an automorphism of the causal
  order is a Lorentz transformation, followed by a dilation by a positive factor and a translation,
  then the Lorentz transformation is orthochronous.
- `SpaceTime.exists_pos_forall_minkowskiProduct_map_eq_mul` : with at least two dimensions of
  space, every automorphism of the causal order which fixes the origin maps the null hyperplanes of
  the light rays along a future-directed lightlike vector `w` to those along the image of `w`, and
  rescales their spacing by a positive factor.
- `SpaceTime.map_add_of_map_zero`, `SpaceTime.map_smul_of_map_zero` : with at least two dimensions
  of space, every automorphism of the causal order which fixes the origin is linear.
- `SpaceTime.exists_pos_isOrthochronous_forall_map_eq_smul_smul` : with at least two dimensions of
  space, every automorphism of the causal order which fixes the origin is an orthochronous Lorentz
  transformation followed by a dilation by a positive factor.

## iii. Table of contents

- A. The interpretation of the causal language
- B. The light cone, the chronological future and null hyperplanes
- C. Minkowski spacetime satisfies the axioms
- D. Translations and Lorentz transformations
- E. Automorphisms of the causal order
- F. Parallel light rays
- G. Null hyperplanes of light rays along a lightlike vector
- H. Automorphisms which fix the origin are Lorentz transformations with a dilation

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 3, for homogeneity and
  the principle of relativity.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S3>. [ref: giulini2006_special_relativity]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2. Theorem 4 there
  is the theorem of Alexandrov and Zeeman.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]
* E. C. Zeeman, Causality Implies the Lorentz Group, J. Math. Phys. 5 (1964), 490–493. The
  theorem is the subject of the whole paper. <https://doi.org/10.1063/1.1704140>. [ref: zeeman_1964]
* S. Foldes, Remarks on antichains in the causality order of space-time, section 4. It gives another
  proof of the theorem. It credits the first proof to Alexandrov and a later, independent proof to
  Zeeman. <https://ar5iv.labs.arxiv.org/html/1206.4376#S4>. [ref: foldes_2012]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector
open ContinuousLinearMap (map_add₂ map_sub₂ map_smul₂)

namespace SpaceTime

variable {d : ℕ}

/-!

## A. The interpretation of the causal language

-/

/-- The causal language interpreted in Minkowski spacetime. An event `q` is in the causal future
of an event `p` if the vector from `p` to `q` is timelike or lightlike, and does not point to the
past. -/
instance causalStructure : Language.causal.Structure (SpaceTime d) where
  RelMap | .causalFuture => fun x => causallyFollows (x 0) (x 1)

/-- The causal future in the causal language is Physlib's `causallyFollows`. -/
lemma mem_causalFuture_iff {p q : SpaceTime d} : q ∈ causalFuture p ↔ causallyFollows p q :=
  Iff.rfl

/-!

## B. The light cone, the chronological future and null hyperplanes

-/

/-- The light cone defined from the causal order alone is the usual future light cone of Minkowski
spacetime. -/
lemma futureLightCone_eq (p : SpaceTime (d + 1)) :
    futureLightCone p = futureLightConeBoundary p := by
  ext q
  simp only [mem_futureLightCone_iff, mem_causalFuture_iff, ← causallyRelated_iff,
    mem_futureLightConeBoundary_iff_forall_causallyFollows]

/-- The chronological future defined from the causal order alone is the interior of the usual
future light cone of Minkowski spacetime. -/
lemma chronologicalFuture_eq (p : SpaceTime (d + 1)) :
    chronologicalFuture p = interiorFutureLightCone p := by
  ext q
  rw [mem_interiorFutureLightCone_iff_causallyFollows_and_notMem, mem_chronologicalFuture_iff,
    mem_causalFuture_iff, futureLightCone_eq]

/-- The null hyperplane defined from the causal order alone is the usual one. Take a light signal
from `p` to a different event `q`. An event `x` is in the null hyperplane of the light ray through
`p` and `q` if and only if the vector from `p` to `x` is orthogonal to the vector from `p` to `q`,
which points along the ray. -/
lemma mem_nullHyperplane_iff {p q x : SpaceTime (d + 1)} (hpq : q ∈ futureLightConeBoundary p)
    (hne : q ≠ p) : x ∈ nullHyperplane p q ↔ ⟪x - p, q - p⟫ₘ = 0 := by
  rw [minkowskiProduct_eq_zero_iff_forall_notMem_interiorFutureLightCone hpq hne,
    causal.mem_nullHyperplane_iff]
  simp only [futureLightCone_eq, chronologicalFuture_eq]

/-!

## C. Minkowski spacetime satisfies the axioms

-/

/-- Minkowski spacetime with at least one dimension of space satisfies the causal axioms. -/
instance model_causalTheory : SpaceTime (d + 1) ⊨ causalTheory := by
  rw [causalTheory.model_iff]
  simp only [mem_causalFuture_iff]
  refine ⟨causallyFollows_refl, fun _ _ => causallyFollows_antisymm,
    fun _ _ _ => causallyFollows_trans, fun p q hpq => ?_, fun p q hpq => ?_⟩
  · simp_rw [futureLightCone_eq]
    exact exists_mem_futureLightConeBoundary_of_causallyFollows hpq
  · rw [chronologicalFuture_eq, chronologicalFuture_eq] at hpq
    exact causallyFollows_of_interiorFutureLightCone_subset hpq

/-!

## D. Translations and Lorentz transformations

-/

/-- A causal statement about any events stays true, or stays false, when all the events are
translated by the same vector `a`. This is the homogeneity of spacetime. -/
lemma realize_add_right_iff {α : Type*} (φ : Language.causal.Formula α) (a : SpaceTime d)
    (v : α → SpaceTime d) : φ.Realize (fun i => v i + a) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (equivOfCausalFuture (Equiv.addRight a) fun _ _ => by
    simp only [Equiv.coe_addRight, mem_causalFuture_iff, causallyFollows_add_right_iff]) φ

/-- A causal statement about any events stays true, or stays false, when an orthochronous Lorentz
transformation acts on all the events. This is the principle of relativity for the causal
order. -/
lemma realize_lorentzGroup_smul_iff {α : Type*} (φ : Language.causal.Formula α)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) (v : α → SpaceTime d) :
    φ.Realize (fun i => Λ • v i) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (equivOfCausalFuture (MulAction.toPerm Λ) fun _ _ => by
    simp only [MulAction.toPerm_apply, mem_causalFuture_iff,
      causallyFollows_lorentzGroup_smul_iff hΛ]) φ

/-!

## E. Automorphisms of the causal order

-/

section

variable (g : SpaceTime (d + 1) ≃[Language.causal] SpaceTime (d + 1)) {p q x : SpaceTime (d + 1)}

/-- Every automorphism of the causal order preserves the light cones of Minkowski spacetime. -/
lemma map_mem_futureLightConeBoundary_iff :
    g q ∈ futureLightConeBoundary (g p) ↔ q ∈ futureLightConeBoundary p := by
  simpa only [futureLightCone_eq] using map_mem_futureLightCone_iff g (p := p) (q := q)

/-- Every automorphism of the causal order preserves the chronological futures of Minkowski
spacetime. -/
lemma map_mem_interiorFutureLightCone_iff :
    g q ∈ interiorFutureLightCone (g p) ↔ q ∈ interiorFutureLightCone p := by
  simpa only [chronologicalFuture_eq] using map_mem_chronologicalFuture_iff g (p := p) (q := q)

/-- Every automorphism of the causal order preserves orthogonality to light signals. Take a light
signal from `p` to a different event `q`. For any event `x`, the vector from `p` to `x` is
orthogonal to the signal if and only if the same holds for the images of the three events. -/
lemma minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff (hpq : q ∈ futureLightConeBoundary p)
    (hne : q ≠ p) : ⟪g x - g p, g q - g p⟫ₘ = 0 ↔ ⟪x - p, q - p⟫ₘ = 0 := by
  rw [← mem_nullHyperplane_iff hpq hne, ← map_mem_nullHyperplane_iff g,
    mem_nullHyperplane_iff ((map_mem_futureLightConeBoundary_iff g).mpr hpq) (g.injective.ne hne)]

/-- Suppose that an automorphism of the causal order applies a Lorentz transformation, then
rescales by a positive factor, and then translates. Then the Lorentz transformation is
orthochronous, so it keeps the direction of time. This holds in every dimension of space. -/
lemma isOrthochronous_of_forall_map_eq_smul_smul_add
    {g : SpaceTime d ≃[Language.causal] SpaceTime d} {c : ℝ} (hc : 0 < c) {Λ : LorentzGroup d}
    {a : SpaceTime d} (hg : ∀ p, g p = c • Λ • p + a) : LorentzGroup.IsOrthochronous Λ := by
  have h : causallyFollows (0 : SpaceTime d) (basis (Sum.inl 0)) := by
    rw [causallyFollows_iff_norm_spatialPart_le, ← spatialPart_sub, ← timeComponent_sub, sub_zero,
      spatialPart_basis_inl, timeComponent_basis_sum_inl, norm_zero]
    exact zero_le_one
  rw [← mem_causalFuture_iff, ← map_mem_causalFuture_iff g, mem_causalFuture_iff,
    causallyFollows_iff_norm_spatialPart_le] at h
  have ht := (norm_nonneg _).trans h
  rw [hg, hg, Lorentz.Vector.smul_zero, _root_.smul_zero, zero_add, timeComponent_add,
    add_sub_cancel_right, timeComponent_smul] at ht
  have hΛt := nonneg_of_mul_nonneg_right ht hc
  rw [LorentzGroup.smul_timeComponent_eq_toVector_minkowskiProduct, minkowskiProduct_symm,
    minkowskiProduct_basis_inl_left] at hΛt
  rw [← LorentzGroup.isOrthochronous_inv_iff,
    LorentzGroup.isOrthochronous_iff_toVector_timeComponet_nonneg]
  exact hΛt

/-!

## F. Parallel light rays

-/

variable {g} {u v w y : SpaceTime (d + 1)}

/-- An automorphism of the causal order which fixes the origin maps nonzero future-directed
lightlike vectors to nonzero future-directed lightlike vectors. -/
lemma map_mem_futureLightConeBoundary_zero_and_map_ne_zero (h0 : g 0 = 0)
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) :
    g v ∈ futureLightConeBoundary 0 ∧ g v ≠ 0 := by
  have h := (map_mem_futureLightConeBoundary_iff g).mpr hv
  rw [h0] at h
  exact ⟨h, fun h' => hv0 (g.injective (h'.trans h0.symm))⟩

/-- Every nonzero future-directed lightlike vector is the image of a nonzero future-directed
lightlike vector under an automorphism of the causal order which fixes the origin. -/
lemma exists_mem_futureLightConeBoundary_ne_zero_and_map_eq (h0 : g 0 = 0)
    (hw : w ∈ futureLightConeBoundary 0) (hw0 : w ≠ 0) :
    ∃ v ∈ futureLightConeBoundary (0 : SpaceTime (d + 1)), v ≠ 0 ∧ g v = w := by
  have h0' : g.symm 0 = 0 := by rw [← h0, g.symm_apply_apply, h0]
  obtain ⟨hv, hv0⟩ := map_mem_futureLightConeBoundary_zero_and_map_ne_zero h0' hw hw0
  exact ⟨g.symm w, hv, hv0, g.apply_symm_apply w⟩

/-- Let `g` be an automorphism of the causal order which fixes the origin, and `v` a nonzero
future-directed lightlike vector. The light signal from an event `y` to `y + v` is parallel to the
one from the origin to `v`. Then the images of the two signals are orthogonal to each other. They
are lightlike, so this means that they are parallel again. -/
lemma minkowskiProduct_map_add_sub_map_eq_zero (h0 : g 0 = 0)
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) : ⟪g (y + v) - g y, g v⟫ₘ = 0 := by
  have hvv := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv
  have hgvv := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary
    (map_mem_futureLightConeBoundary_zero_and_map_ne_zero h0 hv hv0).1
  have horigin (z : SpaceTime (d + 1)) : ⟪g z, g v⟫ₘ = 0 ↔ ⟪z, v⟫ₘ = 0 := by
    simpa [h0] using minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff g (x := z) hv hv0
  by_cases hyv : ⟪y, v⟫ₘ = 0
  · rw [map_sub₂, (horigin y).mpr hyv, sub_zero, horigin, map_add₂, hyv, hvv, add_zero]
  · by_contra hne
    obtain ⟨z, hz⟩ := g.surjective ((⟪g y, g (y + v) - g y⟫ₘ / ⟪g (y + v) - g y, g v⟫ₘ) • g v)
    have hz1 := (horigin z).mp (by rw [hz, map_smul₂, hgvv, _root_.smul_zero])
    have hz2 := (minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff g
      (add_mem_futureLightConeBoundary hv y) (by simpa using hv0)).mp (by
        rw [hz, map_sub₂, map_smul₂, smul_eq_mul, minkowskiProduct_symm (g v),
          div_mul_cancel₀ _ hne, sub_self])
    rw [add_sub_cancel_left, map_sub₂, hz1, zero_sub, neg_eq_zero] at hz2
    exact hyv hz2

/-- An automorphism of the causal order which fixes the origin preserves whether the vector between
two events is orthogonal to a nonzero future-directed lightlike vector. -/
lemma minkowskiProduct_map_sub_map_eq_zero_iff (h0 : g 0 = 0)
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) :
    ⟪g x - g y, g v⟫ₘ = 0 ↔ ⟪x - y, v⟫ₘ = 0 := by
  obtain ⟨hgv, hgv0⟩ := map_mem_futureLightConeBoundary_zero_and_map_ne_zero h0 hv hv0
  have hne : y + v ≠ y := by simpa using hv0
  have hy (z : SpaceTime (d + 1)) : ⟪g z - g y, g (y + v) - g y⟫ₘ = 0 ↔ ⟪z - y, v⟫ₘ = 0 := by
    simpa using minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff g (x := z)
      (add_mem_futureLightConeBoundary hv y) hne
  obtain ⟨c, hc⟩ := (minkowskiProduct_eq_zero_iff_of_lightLike
    (causalCharacter_eq_lightLike_of_mem_futureLightConeBoundary hgv)
    ((lightLike_iff_norm_sq_zero _).mpr ((hy (y + v)).mpr (by
      rw [add_sub_cancel_left, minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv])))
    hgv0).mp (by rw [minkowskiProduct_symm, minkowskiProduct_map_add_sub_map_eq_zero h0 hv hv0])
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hne (g.injective (sub_eq_zero.mp (by simpa using hc)))
  rw [← hy x, hc, map_smul, smul_eq_mul, mul_eq_zero, or_iff_right hc0]

/-- An automorphism `g` of the causal order which fixes the origin keeps parallel light rays
parallel. Let `v` be a nonzero future-directed lightlike vector. If the vector between two events is
a multiple of `v`, then the vector between their images is a multiple of `g v`. -/
lemma exists_map_add_smul_sub_map_eq_smul (h0 : g 0 = 0) (hv : v ∈ futureLightConeBoundary 0)
    (hv0 : v ≠ 0) (x : SpaceTime (d + 1)) (b : ℝ) : ∃ c : ℝ, g (x + b • v) - g x = c • g v := by
  obtain ⟨hgv, hgv0⟩ := map_mem_futureLightConeBoundary_zero_and_map_ne_zero h0 hv hv0
  have hvv := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv
  refine (minkowskiProduct_eq_zero_iff_of_lightLike
    (causalCharacter_eq_lightLike_of_mem_futureLightConeBoundary hgv) ?_ hgv0).mp ?_
  · rw [lightLike_iff_norm_sq_zero, ← mem_futureLightConeBoundary_or_mem_iff,
      map_mem_futureLightConeBoundary_iff, map_mem_futureLightConeBoundary_iff,
      mem_futureLightConeBoundary_or_mem_iff, add_sub_cancel_left, minkowskiProduct_smul_self, hvv,
      mul_zero]
  · rw [minkowskiProduct_symm, minkowskiProduct_map_sub_map_eq_zero_iff h0 hv hv0,
      add_sub_cancel_left, map_smul₂, hvv, _root_.smul_zero]

/-- Let `u` and `v` be two nonzero future-directed lightlike vectors which are not orthogonal, so
they are not parallel. An automorphism of the causal order which fixes the origin maps the sum of a
multiple of `u` and a multiple of `v` to the sum of the images of these multiples. -/
lemma map_smul_add_smul (h0 : g 0 = 0) (hu : u ∈ futureLightConeBoundary 0) (hu0 : u ≠ 0)
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) (huv : ⟪v, u⟫ₘ ≠ 0) (a b : ℝ) :
    g (a • u + b • v) = g (a • u) + g (b • v) := by
  have huu := minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hu
  have horth (x y : SpaceTime (d + 1)) : ⟪g x - g y, g u⟫ₘ = 0 ↔ ⟪x - y, u⟫ₘ = 0 :=
    minkowskiProduct_map_sub_map_eq_zero_iff h0 hu hu0
  obtain ⟨s, hs⟩ := exists_map_add_smul_sub_map_eq_smul h0 hv hv0 (a • u) b
  obtain ⟨t, ht⟩ := exists_map_add_smul_sub_map_eq_smul h0 hv hv0 0 b
  rw [zero_add, h0, sub_zero] at ht
  have hgvu : ⟪g v, g u⟫ₘ ≠ 0 := by simpa [h0, huv] using (horth v 0).not
  have hau : ⟪g (a • u), g u⟫ₘ = 0 := by simpa [h0, huu] using horth (a • u) 0
  have hsum : ⟪g (a • u + b • v) - g (b • v), g u⟫ₘ = 0 := by
    rw [horth, add_sub_cancel_right, map_smul₂, huu, _root_.smul_zero]
  rw [sub_eq_iff_eq_add] at hs
  rw [hs, ht, map_sub₂, map_add₂, map_smul₂, map_smul₂, hau, add_zero, ← sub_smul, smul_eq_zero,
    or_iff_left hgvu, sub_eq_zero] at hsum
  rw [hs, ht, hsum]
  exact add_comm _ _

/-!

## G. Null hyperplanes of light rays along a lightlike vector

-/

/-- Let `g` be an automorphism of the causal order which fixes the origin, and `w` a nonzero
future-directed lightlike vector. If two events have the same Minkowski product with `w`, then their
images have the same Minkowski product with `g w`. Geometrically, `g` maps each null hyperplane of a
light ray along `w` into a null hyperplane of a light ray along `g w`. -/
lemma minkowskiProduct_map_eq_of_minkowskiProduct_eq (h0 : g 0 = 0)
    (hw : w ∈ futureLightConeBoundary 0) (hw0 : w ≠ 0) (h : ⟪x, w⟫ₘ = ⟪y, w⟫ₘ) :
    ⟪g x, g w⟫ₘ = ⟪g y, g w⟫ₘ := by
  rw [← sub_eq_zero, ← map_sub₂, minkowskiProduct_map_sub_map_eq_zero_iff h0 hw hw0, map_sub₂, h,
    sub_self]

/-- Let `g` be an automorphism of the causal order which fixes the origin, and `w` a nonzero
future-directed lightlike vector. If an event has a positive Minkowski product with `w`, then its
image has a positive Minkowski product with `g w`. -/
lemma minkowskiProduct_map_pos_of_minkowskiProduct_pos (h0 : g 0 = 0)
    (hw : w ∈ futureLightConeBoundary 0) (hw0 : w ≠ 0) (hx : 0 < ⟪x, w⟫ₘ) :
    0 < ⟪g x, g w⟫ₘ := by
  have ht := timeComponent_pos_of_mem_futureLightConeBoundary hw hw0
  have hy := add_smul_basis_mem_interiorFutureLightCone (0 : SpaceTime (d + 1)) (div_pos hx ht)
  rw [zero_add] at hy
  rw [minkowskiProduct_map_eq_of_minkowskiProduct_eq h0 hw hw0
    (y := (⟪x, w⟫ₘ / w.timeComponent) • basis (Sum.inl 0)) (by
      rw [map_smul₂, smul_eq_mul, minkowskiProduct_basis_inl_left, div_mul_cancel₀ _ ht.ne'])]
  obtain ⟨hgw, hgw0⟩ := map_mem_futureLightConeBoundary_zero_and_map_ne_zero h0 hw hw0
  have h := minkowskiProduct_pos_of_mem_interiorFutureLightCone
    ((map_mem_interiorFutureLightCone_iff g).mpr hy) hgw hgw0
  rwa [h0, sub_zero] at h

/-- Let `g` be an automorphism of the causal order which fixes the origin. Two vectors are equal if
they have the same Minkowski product with the image under `g` of every nonzero future-directed
lightlike vector. -/
lemma eq_of_forall_minkowskiProduct_map_eq (h0 : g 0 = 0)
    (h : ∀ w ∈ futureLightConeBoundary (0 : SpaceTime (d + 1)), w ≠ 0 →
      ⟪x, g w⟫ₘ = ⟪y, g w⟫ₘ) : x = y := by
  rw [← sub_eq_zero]
  refine eq_zero_of_forall_minkowskiProduct_eq_zero fun w' hw' hw'0 => ?_
  obtain ⟨w, hw, hw0, rfl⟩ := exists_mem_futureLightConeBoundary_ne_zero_and_map_eq h0 hw' hw'0
  rw [map_sub₂, h w hw hw0, sub_self]

end

/-!

## H. Automorphisms which fix the origin are Lorentz transformations with a dilation

-/

variable {g : SpaceTime (d + 2) ≃[Language.causal] SpaceTime (d + 2)} {w x y : SpaceTime (d + 2)}

/-- Let `g` be an automorphism of the causal order which fixes the origin, and `w` a nonzero
future-directed lightlike vector. The Minkowski product of the image of a sum with `g w` is the sum
of the Minkowski products of the images. This needs at least two dimensions of space. -/
lemma minkowskiProduct_map_add (h0 : g 0 = 0) (hw : w ∈ futureLightConeBoundary 0) (hw0 : w ≠ 0)
    (x y : SpaceTime (d + 2)) : ⟪g (x + y), g w⟫ₘ = ⟪g x, g w⟫ₘ + ⟪g y, g w⟫ₘ := by
  obtain ⟨u, hu, hu0, huw, -⟩ := exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero
    hw hw0 hw hw0
  obtain ⟨v, hv, hv0, huv, hvw⟩ := exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero
    hu hu0 hw hw0
  rw [minkowskiProduct_symm] at huw hvw
  have hvu : ⟪v, u⟫ₘ ≠ 0 := by rwa [minkowskiProduct_symm]
  have hx : ⟪x, w⟫ₘ = ⟪(⟪x, w⟫ₘ / ⟪u, w⟫ₘ) • u, w⟫ₘ := by
    rw [map_smul₂, smul_eq_mul, div_mul_cancel₀ _ huw]
  have hy : ⟪y, w⟫ₘ = ⟪(⟪y, w⟫ₘ / ⟪v, w⟫ₘ) • v, w⟫ₘ := by
    rw [map_smul₂, smul_eq_mul, div_mul_cancel₀ _ hvw]
  have hxy : ⟪x + y, w⟫ₘ = ⟪(⟪x, w⟫ₘ / ⟪u, w⟫ₘ) • u + (⟪y, w⟫ₘ / ⟪v, w⟫ₘ) • v, w⟫ₘ := by
    rw [map_add₂, map_add₂, ← hx, ← hy]
  rw [minkowskiProduct_map_eq_of_minkowskiProduct_eq h0 hw hw0 hx,
    minkowskiProduct_map_eq_of_minkowskiProduct_eq h0 hw hw0 hy,
    minkowskiProduct_map_eq_of_minkowskiProduct_eq h0 hw hw0 hxy,
    map_smul_add_smul h0 hu hu0 hv hv0 hvu, map_add₂]

/-- Let `g` be an automorphism of the causal order which fixes the origin, and `w` a nonzero
future-directed lightlike vector. Then the Minkowski product of the image of any event with `g w`
is a positive constant times the Minkowski product of the event with `w`. So the null hyperplanes of
the light rays along `w` are mapped to those along `g w`, with their spacing rescaled by the same
factor. This needs at least two dimensions of space. No continuity of `g` is assumed. Positivity,
which comes from the causal order, already forces the rescaling to be multiplication by a
constant. -/
lemma exists_pos_forall_minkowskiProduct_map_eq_mul (h0 : g 0 = 0)
    (hw : w ∈ futureLightConeBoundary 0) (hw0 : w ≠ 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ x, ⟪g x, g w⟫ₘ = k * ⟪x, w⟫ₘ := by
  set e : SpaceTime (d + 2) := (w.timeComponent)⁻¹ • basis (Sum.inl 0) with he
  have hew : ⟪e, w⟫ₘ = 1 := by
    have ht := timeComponent_pos_of_mem_futureLightConeBoundary hw hw0
    rw [he, map_smul₂, smul_eq_mul, minkowskiProduct_basis_inl_left, inv_mul_cancel₀ ht.ne']
  let φ : ℝ →+ ℝ := AddMonoidHom.mk' (fun s => ⟪g (s • e), g w⟫ₘ) fun s t => by
    simp only [add_smul, minkowskiProduct_map_add h0 hw hw0]
  have hφ (x : SpaceTime (d + 2)) : ⟪g x, g w⟫ₘ = φ ⟪x, w⟫ₘ :=
    minkowskiProduct_map_eq_of_minkowskiProduct_eq h0 hw hw0
      (by rw [map_smul₂, hew, smul_eq_mul, mul_one])
  have hpos {s : ℝ} (hs : 0 < s) : 0 < φ s :=
    minkowskiProduct_map_pos_of_minkowskiProduct_pos h0 hw hw0
      (by rwa [map_smul₂, hew, smul_eq_mul, mul_one])
  refine ⟨φ 1, hpos one_pos, fun x => ?_⟩
  rw [hφ, mul_comm, φ.apply_eq_mul_apply_one_of_pos fun s => hpos]

/-- Let `g` be an automorphism of the causal order which fixes the origin, and `u` and `w` two
nonzero future-directed lightlike vectors. Then `g` rescales the spacing of the null hyperplanes of
the light rays along `u` and along `w` by the same factor. This needs at least two dimensions of
space. -/
lemma eq_of_forall_minkowskiProduct_map_eq_mul (h0 : g 0 = 0) {u : SpaceTime (d + 2)}
    (hu : u ∈ futureLightConeBoundary 0) (hu0 : u ≠ 0) (hw : w ∈ futureLightConeBoundary 0)
    (hw0 : w ≠ 0) {k k' : ℝ} (hk : ∀ x, ⟪g x, g u⟫ₘ = k * ⟪x, u⟫ₘ)
    (hk' : ∀ x, ⟪g x, g w⟫ₘ = k' * ⟪x, w⟫ₘ) : k = k' := by
  have hpair {u w : SpaceTime (d + 2)} {k k' : ℝ} (huw : ⟪u, w⟫ₘ ≠ 0)
      (hk : ∀ x, ⟪g x, g u⟫ₘ = k * ⟪x, u⟫ₘ) (hk' : ∀ x, ⟪g x, g w⟫ₘ = k' * ⟪x, w⟫ₘ) :
      k = k' := by
    have h := hk w
    rw [minkowskiProduct_symm, hk', minkowskiProduct_symm w u] at h
    exact (mul_right_cancel₀ huw h).symm
  obtain ⟨v, hv, hv0, huv, hwv⟩ := exists_mem_futureLightConeBoundary_minkowskiProduct_ne_zero
    hu hu0 hw hw0
  obtain ⟨kv, -, hkv⟩ := exists_pos_forall_minkowskiProduct_map_eq_mul h0 hv hv0
  exact (hpair huv hk hkv).trans (hpair hwv hk' hkv).symm

/-- An automorphism of the causal order which fixes the origin maps the sum of two vectors to the
sum of their images. This needs at least two dimensions of space. -/
lemma map_add_of_map_zero (h0 : g 0 = 0) (x y : SpaceTime (d + 2)) : g (x + y) = g x + g y :=
  eq_of_forall_minkowskiProduct_map_eq h0 fun w hw hw0 => by
    rw [minkowskiProduct_map_add h0 hw hw0, map_add₂]

/-- An automorphism of the causal order which fixes the origin maps a multiple of a vector to the
same multiple of its image. This needs at least two dimensions of space. -/
lemma map_smul_of_map_zero (h0 : g 0 = 0) (c : ℝ) (x : SpaceTime (d + 2)) :
    g (c • x) = c • g x :=
  eq_of_forall_minkowskiProduct_map_eq h0 fun w hw hw0 => by
    obtain ⟨k, -, hk⟩ := exists_pos_forall_minkowskiProduct_map_eq_mul h0 hw hw0
    rw [hk, map_smul₂, map_smul₂, hk, smul_eq_mul, smul_eq_mul]
    ring

/-- An automorphism of the causal order which fixes the origin multiplies all Minkowski products
by the same positive constant. This needs at least two dimensions of space. -/
lemma exists_pos_forall_minkowskiProduct_map_map_eq_mul (h0 : g 0 = 0) :
    ∃ k : ℝ, 0 < k ∧ ∀ x y, ⟪g x, g y⟫ₘ = k * ⟪x, y⟫ₘ := by
  have he := basis_add_smul_basis_mem_futureLightConeBoundary (d := d + 2) 0 (s := 1) (one_pow 2)
  have he0 : (basis (Sum.inl 0) + (1 : ℝ) • basis (Sum.inr 0) : SpaceTime (d + 2)) ≠ 0 :=
    fun h => by simpa [basis_apply] using congrArg (· (Sum.inl 0)) h
  obtain ⟨k, hk, hke⟩ := exists_pos_forall_minkowskiProduct_map_eq_mul h0 he he0
  refine ⟨k, hk, fun x y => ?_⟩
  have hw {w : SpaceTime (d + 2)} (hw : w ∈ futureLightConeBoundary 0) (hw0 : w ≠ 0) :
      ⟪g x, g w⟫ₘ = k * ⟪x, w⟫ₘ := by
    obtain ⟨k', -, hk'⟩ := exists_pos_forall_minkowskiProduct_map_eq_mul h0 hw hw0
    rw [hk', eq_of_forall_minkowskiProduct_map_eq_mul h0 hw hw0 he he0 hk' hke]
  obtain ⟨u, v, ⟨hu, hu0⟩, ⟨hv, hv0⟩, a, b, rfl⟩ :=
    exists_eq_smul_add_smul_mem_futureLightConeBoundary y
  rw [map_add_of_map_zero h0, map_smul_of_map_zero h0, map_smul_of_map_zero h0, map_add, map_smul,
    map_smul, map_add, map_smul, map_smul, hw hu hu0, hw hv hv0]
  simp only [smul_eq_mul]
  ring

/-- An automorphism of the causal order which fixes the origin is an orthochronous Lorentz
transformation followed by a dilation by a positive factor. This needs at least two dimensions of
space. -/
lemma exists_pos_isOrthochronous_forall_map_eq_smul_smul (h0 : g 0 = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ Λ : LorentzGroup (d + 2), LorentzGroup.IsOrthochronous Λ ∧
      ∀ p, g p = c • Λ • p := by
  obtain ⟨k, hk, hgk⟩ := exists_pos_forall_minkowskiProduct_map_map_eq_mul h0
  let f : SpaceTime (d + 2) →ₗ[ℝ] SpaceTime (d + 2) :=
    { toFun := g, map_add' := map_add_of_map_zero h0, map_smul' := map_smul_of_map_zero h0 }
  obtain ⟨Λ, hΛ⟩ := exists_forall_eq_smul_of_minkowskiProduct_eq_mul (f := f) hk hgk
  have hc := Real.sqrt_pos.mpr hk
  exact ⟨√k, hc, Λ, isOrthochronous_of_forall_map_eq_smul_smul_add (g := g) (a := 0) hc
    fun p => (hΛ p).trans (add_zero _).symm, hΛ⟩

end SpaceTime
