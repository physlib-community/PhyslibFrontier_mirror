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

Finally we look at an arbitrary bijection of Minkowski spacetime which preserves cause and effect.
In the causal language it is an isomorphism from Minkowski spacetime to itself. It preserves light
cones, chronological futures, and whether a vector is orthogonal to a light signal. If it also fixes
the origin, it has two more properties. It keeps parallel light rays parallel. It also maps a sum of
multiples of two non-parallel future-directed lightlike vectors to the sum of the images of these
multiples. We do not assume that the bijection is linear or continuous.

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

## iii. Table of contents

- A. The interpretation of the causal language
- B. The light cone, the chronological future and null hyperplanes
- C. Minkowski spacetime satisfies the axioms
- D. Translations and Lorentz transformations
- E. Automorphisms of the causal order
- F. Parallel light rays

## iv. References

* Giulini, Algebraic and geometric structures of Special Relativity, section 3, for homogeneity and
  the principle of relativity.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S3>. [ref: giulini2006_special_relativity]
* Giulini, Algebraic and geometric structures of Special Relativity, section 5.2.
  <https://ar5iv.labs.arxiv.org/html/math-ph/0602018#S5.SS2>. [ref: giulini2006_special_relativity]

-/

@[expose] public section

open FirstOrder Language Language.causal Lorentz.Vector

namespace SpaceTime

variable {d : ℕ}

/-!

## A. The interpretation of the causal language

-/

/-- The causal language interpreted in Minkowski spacetime: an event `q` is in the causal future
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

/-- Homogeneity of spacetime: a causal statement about any events stays true, or stays false, when
all the events are translated by the same vector `a`. -/
lemma realize_add_right_iff {α : Type*} (φ : Language.causal.Formula α) (a : SpaceTime d)
    (v : α → SpaceTime d) : φ.Realize (fun i => v i + a) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (equivOfCausalFuture (Equiv.addRight a) fun _ _ => by
    simp only [Equiv.coe_addRight, mem_causalFuture_iff, causallyFollows_add_right_iff]) φ

/-- The principle of relativity for the causal order: a causal statement about any events stays
true, or stays false, when an orthochronous Lorentz transformation acts on all the events. -/
lemma realize_lorentzGroup_smul_iff {α : Type*} (φ : Language.causal.Formula α)
    {Λ : LorentzGroup d} (hΛ : LorentzGroup.IsOrthochronous Λ) (v : α → SpaceTime d) :
    φ.Realize (fun i => Λ • v i) ↔ φ.Realize v :=
  StrongHomClass.realize_formula (equivOfCausalFuture (MulAction.toPerm Λ) fun _ _ => by
    simp only [MulAction.toPerm_apply, mem_causalFuture_iff,
      causallyFollows_lorentzGroup_smul_iff hΛ]) φ

/-!

## E. Automorphisms of the causal order

-/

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

/-!

## F. Parallel light rays

-/

variable {g} {u v y : SpaceTime (d + 1)}

/-- An automorphism of the causal order which fixes the origin maps nonzero future-directed
lightlike vectors to nonzero future-directed lightlike vectors. -/
lemma map_mem_futureLightConeBoundary_zero_and_map_ne_zero (h0 : g 0 = 0)
    (hv : v ∈ futureLightConeBoundary 0) (hv0 : v ≠ 0) :
    g v ∈ futureLightConeBoundary 0 ∧ g v ≠ 0 := by
  have h := (map_mem_futureLightConeBoundary_iff g).mpr hv
  rw [h0] at h
  exact ⟨h, fun h' => hv0 (g.injective (h'.trans h0.symm))⟩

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
  · rw [minkowskiProduct_sub_left, (horigin y).mpr hyv, sub_zero, horigin,
      minkowskiProduct_add_left, hyv, hvv, add_zero]
  · by_contra hne
    obtain ⟨z, hz⟩ := g.surjective ((⟪g y, g (y + v) - g y⟫ₘ / ⟪g (y + v) - g y, g v⟫ₘ) • g v)
    have hz1 := (horigin z).mp (by rw [hz, minkowskiProduct_smul_left, hgvv, mul_zero])
    have hz2 := (minkowskiProduct_map_sub_map_map_sub_map_eq_zero_iff g
      (add_mem_futureLightConeBoundary hv y) (by simpa using hv0)).mp (by
        rw [hz, minkowskiProduct_sub_left, minkowskiProduct_smul_left,
          minkowskiProduct_symm (g v), div_mul_cancel₀ _ hne, sub_self])
    rw [add_sub_cancel_left, minkowskiProduct_sub_left, hz1, zero_sub, neg_eq_zero] at hz2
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
  obtain ⟨c, hc⟩ := exists_eq_smul_of_minkowskiProduct_eq_zero hgv hgv0
    ((hy (y + v)).mpr (by
      rw [add_sub_cancel_left, minkowskiProduct_self_eq_zero_of_mem_futureLightConeBoundary hv]))
    (minkowskiProduct_map_add_sub_map_eq_zero h0 hv hv0)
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
  refine exists_eq_smul_of_minkowskiProduct_eq_zero hgv hgv0 ?_ ?_
  · rw [← mem_futureLightConeBoundary_or_mem_iff, map_mem_futureLightConeBoundary_iff,
      map_mem_futureLightConeBoundary_iff, mem_futureLightConeBoundary_or_mem_iff,
      add_sub_cancel_left, minkowskiProduct_smul_self, hvv, mul_zero]
  · rw [minkowskiProduct_map_sub_map_eq_zero_iff h0 hv hv0, add_sub_cancel_left,
      minkowskiProduct_smul_left, hvv, mul_zero]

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
    rw [horth, add_sub_cancel_right, minkowskiProduct_smul_left, huu, mul_zero]
  rw [sub_eq_iff_eq_add] at hs
  rw [hs, ht, minkowskiProduct_sub_left, minkowskiProduct_add_left, minkowskiProduct_smul_left,
    minkowskiProduct_smul_left, hau, add_zero, ← sub_mul, mul_eq_zero, or_iff_left hgvu,
    sub_eq_zero] at hsum
  rw [hs, ht, hsum]
  exact add_comm _ _

end SpaceTime
