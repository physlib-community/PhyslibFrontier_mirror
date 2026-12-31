/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.BlochPhaseQuotient
public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.FirstBrillouinZone

/-!

# The Brillouin torus

## i. Overview

The Brillouin torus is wave vector space modulo the reciprocal lattice. In a space-filling
crystal with reciprocal primitive vectors it has one circle for each primitive translation.
The coordinate on each circle is the corresponding Bloch phase. For a two-dimensional crystal
these coordinates identify the Brillouin torus with a product of two circles.

A choice of angles gives a wave vector representative by expansion in reciprocal primitive
vectors. Increasing an angle by a full turn shifts this representative by the corresponding
reciprocal primitive vector. The inverse coordinate map is continuous into the quotient even
across the branch cut of the principal argument.

## ii. Key results

- `Crystal.Embedding.IsReciprocalBasis.brillouinTorusEquiv` : the homeomorphism from the
  Brillouin torus to a product of circles.
- `Crystal.Embedding.IsReciprocalBasis.brillouinTorusEquiv_symm_apply` : reconstruction of
  crystal momentum from the primitive translation phases.

## iii. Table of contents

- A. Circle coordinates
- B. Addition and reversal
- C. Reconstruction of crystal momentum

## iv. References

* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 8 (Bloch's theorem).
  [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding.IsReciprocalBasis

open scoped Real

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {R : Embedding C E}
  {ι : Type*} [Fintype ι] {B : Module.Basis ι ℤ G} {b : ι → E}
  (hb : R.IsReciprocalBasis B b) (h : R.IsSpaceFilling)

/-! ## A. Circle coordinates -/

/-- The Brillouin torus in Bloch phase coordinates for the primitive translations.
Each coordinate runs over a circle. -/
noncomputable def brillouinTorusEquiv : (E ⧸ R.reciprocalLattice) ≃ₜ (ι → Circle) := by
  letI : CompactSpace (E ⧸ R.reciprocalLattice) := by
    obtain ⟨A, _⟩ := hb.exists_basis_vector h
    let := A.finiteDimensional_of_finite
    constructor
    rw [← R.image_mk_firstBrillouinZone]
    exact (hb.isCompact_firstBrillouinZone h).image QuotientAddGroup.continuous_mk
  let e := Equiv.ofBijective _
    ⟨R.injective_blochPhaseQuotient_basis B, hb.surjective_blochPhaseQuotient_basis⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := e)
    (continuous_pi fun i => R.continuous_blochPhaseQuotient_apply (B i))

/-- Each circle coordinate on the Brillouin torus is the Bloch phase of the corresponding
primitive translation. -/
lemma brillouinTorusEquiv_apply (p : E ⧸ R.reciprocalLattice) (i : ι) :
    hb.brillouinTorusEquiv h p i = R.blochPhaseQuotient p (B i) := rfl

/-- The coordinates of a wave vector on the Brillouin torus are its primitive Bloch phases. -/
@[simp] lemma brillouinTorusEquiv_mk (k : E) (i : ι) :
    hb.brillouinTorusEquiv h k i = R.blochPhase k (B i) := rfl

/-! ## B. Addition and reversal -/

/-- The zone centre has unit phase in every circle coordinate on the Brillouin torus. -/
@[simp] lemma brillouinTorusEquiv_zero : hb.brillouinTorusEquiv h 0 = 1 := by
  ext i : 1
  rw [brillouinTorusEquiv_apply, blochPhaseQuotient_zero]
  rfl

/-- Crystal momenta add by coordinatewise multiplication on the Brillouin torus. -/
lemma brillouinTorusEquiv_add (p q : E ⧸ R.reciprocalLattice) :
    hb.brillouinTorusEquiv h (p + q) = hb.brillouinTorusEquiv h p * hb.brillouinTorusEquiv h q := by
  funext i
  rw [brillouinTorusEquiv_apply, blochPhaseQuotient_add]
  rfl

/-- Crystal momentum reversal inverts each circle coordinate on the Brillouin torus. -/
lemma brillouinTorusEquiv_neg (p : E ⧸ R.reciprocalLattice) :
    hb.brillouinTorusEquiv h (-p) = (hb.brillouinTorusEquiv h p)⁻¹ := by
  funext i
  rw [brillouinTorusEquiv_apply, blochPhaseQuotient_neg]
  exact AddChar.inv_apply' _ _

/-! ## C. Reconstruction of crystal momentum -/

/-- Reciprocal coordinates in turns give the angles on the Brillouin torus. -/
lemma brillouinTorusEquiv_sum_smul (x : ι → ℝ) :
    hb.brillouinTorusEquiv h (∑ i, x i • b i : E) = fun i => Circle.exp (x i * (2 * π)) :=
  funext (hb.blochPhaseQuotient_sum_smul x)

/-- The principal arguments of the Bloch phases for the primitive translations, measured in
turns, give reciprocal coordinates of a representative of
crystal momentum. -/
lemma brillouinTorusEquiv_symm_apply (z : ι → Circle) :
    (hb.brillouinTorusEquiv h).symm z = ↑(∑ i, ((z i : ℂ).arg / (2 * π)) • b i : E) := by
  apply (hb.brillouinTorusEquiv h).injective
  rw [Homeomorph.apply_symm_apply, hb.brillouinTorusEquiv_sum_smul h
    (fun i => (z i : ℂ).arg / (2 * π))]
  funext i
  rw [div_mul_cancel₀ _ (by positivity), Circle.exp_arg]

end Physlib.CondensedMatter.Crystal.Embedding.IsReciprocalBasis
