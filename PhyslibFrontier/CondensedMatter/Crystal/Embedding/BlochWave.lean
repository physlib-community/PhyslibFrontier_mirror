/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.BlochPhase
/-!

# Bloch waves on the sites of a crystal

## i. Overview

In a tight-binding description, an electron sits on the sites of a crystal. Its wave function gives
one complex amplitude for each site. A Bloch wave with wave vector `k` is a wave function that is
multiplied by the Bloch phase of `k` under each translation of the crystal.

A Bloch wave is fixed by its amplitudes in the reference cell. Its amplitude in any other cell is
the amplitude in the reference cell times the Bloch phase of that cell. So a crystal with two sites
in each cell, such as graphene, has Bloch waves with two free amplitudes for each wave vector.

A Bloch wave is a plane wave times a function with the periodicity of the crystal. The electron is
equally likely to be found in every cell. Two wave vectors that differ by a reciprocal lattice
vector have the same Bloch waves.

## ii. Key results

- `Crystal.Embedding.blochWave` : the Bloch wave with a given wave vector and given amplitudes in
  the reference cell.
- `Crystal.Embedding.eq_blochWave_iff` : the Bloch waves are the wave functions that are multiplied
  by the Bloch phases of the wave vector under translations.
- `Crystal.Embedding.blochWave_eq_exp_mul` : a Bloch wave is a plane wave times a function with the
  periodicity of the crystal.
- `Crystal.Embedding.blochWave_add_of_mem_reciprocalLattice` : adding a reciprocal lattice vector to
  the wave vector does not change the Bloch waves.

## iii. Table of contents

- A. The Bloch waves
- B. Translations of a Bloch wave
- C. Bloch waves and plane waves
- D. Bloch waves and the reciprocal lattice

## iv. References

* F. Bloch, Über die Quantenmechanik der Elektronen in Kristallgittern, Z. Phys. 52 (1929),
  555–600, §§ 1–2 (Bloch waves in a periodic potential and tight-binding combinations of atomic
  orbitals), <https://doi.org/10.1007/BF01339455>. [ref: bloch_1929]
* F. Göhmann, Introduction to Solid State Physics, lecture L5, Section 5.1 (lattice momentum and
  Bloch's theorem), <https://arxiv.org/html/2101.01780#S5.SS1>. [ref: goehmann_solid_state_2021]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 8 (Bloch's theorem) and Chapter 10
  (Bloch waves built from the orbitals of the atoms). [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal.Embedding

open Complex
open scoped RealInnerProductSpace

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)

/-! ## A. The Bloch waves -/

/-- The Bloch wave with wave vector `k` and given amplitudes in the reference cell (Bloch 1929).
Its amplitude at a site is the amplitude at the same site of the reference cell times the Bloch
phase of the translation to the cell of the site. It depends linearly on the amplitudes in the
reference cell. -/
noncomputable def blochWave (k : E) : (C.UnitCell → ℂ) →ₗ[ℂ] (C.Site → ℂ) where
  toFun u x := R.blochPhase k x.cell * u x.label
  map_add' u u' := by ext x; simp [mul_add]
  map_smul' c u := by ext x; simp [mul_left_comm]

/-- The amplitude of a Bloch wave at a site is the amplitude in the reference cell times the Bloch
phase of the cell. -/
lemma blochWave_apply (k : E) (u : C.UnitCell → ℂ) (x : C.Site) :
    R.blochWave k u x = R.blochPhase k x.cell * u x.label := rfl

/-- A Bloch wave has the given amplitudes in the reference cell. -/
@[simp] lemma blochWave_ref (k : E) (u : C.UnitCell → ℂ) (i : C.UnitCell) :
    R.blochWave k u (Site.ref i) = u i := by
  simp [blochWave_apply]

/-- Bloch waves with the same wave vector are equal only if they have the same amplitudes in the
reference cell. -/
lemma blochWave_injective (k : E) : Function.Injective (R.blochWave k) := fun u u' h => by
  ext i
  rw [← R.blochWave_ref k u, h, blochWave_ref]

/-- An electron in a Bloch wave is equally likely to be found at the same site of every cell. -/
lemma norm_blochWave (k : E) (u : C.UnitCell → ℂ) (x : C.Site) :
    ‖R.blochWave k u x‖ = ‖u x.label‖ := by
  simp [blochWave_apply]

/-! ## B. Translations of a Bloch wave -/

/-- Under a translation of the crystal, a Bloch wave is multiplied by the Bloch phase of its wave
vector. -/
lemma blochWave_vadd (k : E) (u : C.UnitCell → ℂ) (a : G) (x : C.Site) :
    R.blochWave k u (a +ᵥ x) = R.blochPhase k a * R.blochWave k u x := by
  simp [blochWave_apply, AddChar.map_add_eq_mul, mul_assoc]

/-- A wave function on the sites is a Bloch wave exactly when every translation multiplies it by
the Bloch phase of the wave vector. -/
lemma eq_blochWave_iff {k : E} {ψ : C.Site → ℂ} :
    ψ = R.blochWave k (fun i => ψ (Site.ref i)) ↔
      ∀ (a : G) (x : C.Site), ψ (a +ᵥ x) = R.blochPhase k a * ψ x := by
  refine ⟨fun h a x => ?_, fun h => funext fun x => ?_⟩
  · rw [h, blochWave_vadd]
  · rw [blochWave_apply, ← h, Site.vadd_def, add_zero]

/-! ## C. Bloch waves and plane waves -/

/-- The plane wave with wave vector `k` is a Bloch wave with wave vector `k`. -/
lemma exp_inner_position_eq_blochWave (k : E) :
    (fun x : C.Site => exp (I * ⟪k, R.position x⟫)) =
      R.blochWave k (fun i => exp (I * ⟪k, R.position (Site.ref i)⟫)) :=
  R.eq_blochWave_iff.2 (R.exp_inner_position_vadd k)

/-- A Bloch wave is a plane wave times a function of the site that is the same in every cell. -/
lemma blochWave_eq_exp_mul (k : E) (u : C.UnitCell → ℂ) (x : C.Site) :
    R.blochWave k u x = exp (I * ⟪k, R.position x⟫) *
      (exp (-(I * ⟪k, R.position (Site.ref x.label)⟫)) * u x.label) := by
  rw [congrFun (R.exp_inner_position_eq_blochWave k) x, blochWave_apply, blochWave_apply,
    mul_assoc, ← mul_assoc (exp _), ← exp_add, add_neg_cancel, exp_zero, one_mul]

/-! ## D. Bloch waves and the reciprocal lattice -/

/-- The Bloch waves do not change when a reciprocal lattice vector is added to the wave vector. -/
lemma blochWave_add_of_mem_reciprocalLattice (k : E) {g : E} (hg : g ∈ R.reciprocalLattice) :
    R.blochWave (k + g) = R.blochWave k := by
  ext u x
  simp [blochWave_apply, R.blochPhase_add_of_mem_reciprocalLattice k hg]

end Physlib.CondensedMatter.Crystal.Embedding
