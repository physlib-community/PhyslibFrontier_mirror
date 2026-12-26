/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.CondensedMatter.Crystal.Embedding.BlochWave
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Complex.Basic
/-!

# Tight-binding models of a crystal

## i. Overview

In a tight-binding model, an electron sits on the sites of a crystal and hops between them. The
model is given by the matrix elements of its Hamiltonian between states localised on the sites. The
matrix element between two different sites is the amplitude for the electron to hop from one to the
other. The matrix element of a site with itself is the on-site energy.

The matrix elements have three properties. They do not change when both sites are moved by the same
translation of the crystal. They are Hermitian, so that energies are real. Each site is joined by
hopping to finitely many sites only. In graphene, for example, an electron hops to the three nearest
neighbours of an atom, and with a smaller amplitude to its six next-nearest neighbours.

A wave function gives a complex amplitude for each site. The Hamiltonian acts on all wave functions
on the sites, because hopping has a finite range. The wave functions need not be normalisable. So
the Hamiltonian also acts on Bloch waves, which extend over the whole crystal.

The Hamiltonian commutes with the translations of the crystal. So it takes a Bloch wave to a Bloch
wave with the same wave vector.

Physlib's `TightBindingChain` is the tight-binding model of a finite ring of sites with
nearest-neighbour hopping.

## ii. Key results

- `Crystal.TightBindingModel` : a translation-invariant, Hermitian Hamiltonian of finite range,
  given by its matrix elements between the sites of a crystal.
- `Crystal.TightBindingModel.hamiltonian` : the Hamiltonian acting on wave functions on the sites.
- `Crystal.TightBindingModel.hamiltonian_single` : the Hamiltonian applied to a state localised on
  one site gives the matrix elements.
- `Crystal.TightBindingModel.hamiltonian_comp_vadd` : the Hamiltonian commutes with the translations
  of the crystal.
- `Crystal.TightBindingModel.hamiltonian_blochWave_eq_blochWave` : the Hamiltonian takes a Bloch
  wave to a Bloch wave with the same wave vector.

## iii. Table of contents

- A. Tight-binding models
- B. The Hamiltonian
- C. Translation symmetry

## iv. References

* A. H. Castro Neto, F. Guinea, N. M. R. Peres, K. S. Novoselov and A. K. Geim, The electronic
  properties of graphene, Section II.A, Eq. (5) (the tight-binding Hamiltonian of graphene),
  <https://ar5iv.labs.arxiv.org/html/0709.1163#S2.SS1>. [ref: castro_neto_graphene_2009]
* N. W. Ashcroft and N. D. Mermin, Solid State Physics, Chapter 10 (the tight-binding method).
  [ref: ashcroft_mermin_1976]

-/

@[expose] public section

namespace Physlib.CondensedMatter.Crystal

open scoped ComplexConjugate

variable {G : Type*} [AddCommGroup G] [AddGroup.FG G] {C : Crystal G}

/-! ## A. Tight-binding models -/

/-- A tight-binding model of an electron on the sites of a crystal, given by the matrix elements of
its Hamiltonian between states localised on the sites. The Hamiltonian is Hermitian, has the
translation symmetry of the crystal and has a finite range. -/
@[ext] structure TightBindingModel (C : Crystal G) where
  /-- The matrix element of the Hamiltonian between the states localised on two sites. For different
  sites it is the hopping amplitude from the second site to the first. For equal sites it is the
  on-site energy. -/
  matrixElement : C.Site → C.Site → ℂ
  /-- Moving both sites by the same translation does not change the matrix element. -/
  matrixElement_vadd : ∀ (a : G) (x y : C.Site),
    matrixElement (a +ᵥ x) (a +ᵥ y) = matrixElement x y
  /-- The Hamiltonian is Hermitian. -/
  conj_matrixElement : ∀ x y : C.Site, conj (matrixElement x y) = matrixElement y x
  /-- Each site is joined by hopping to finitely many sites only. -/
  hasFiniteSupport_matrixElement : ∀ x : C.Site, (matrixElement x).HasFiniteSupport

namespace TightBindingModel

variable (T : TightBindingModel C)

/-- The on-site energies are real. -/
lemma im_matrixElement_self (x : C.Site) : (T.matrixElement x x).im = 0 :=
  Complex.conj_eq_iff_im.1 (T.conj_matrixElement x x)

/-! ## B. The Hamiltonian -/

/-- Only finitely many sites contribute to the Hamiltonian applied to a wave function at a given
site. -/
lemma hasFiniteSupport_matrixElement_mul (x : C.Site) (ψ : C.Site → ℂ) :
    (fun y => T.matrixElement x y * ψ y).HasFiniteSupport :=
  (T.hasFiniteSupport_matrixElement x).subset (Function.support_mul_subset_left _ _)

/-- The Hamiltonian of a tight-binding model, acting on wave functions on the sites of the crystal.
At each site it adds up the amplitudes of all sites, each multiplied by the matrix element for
hopping from there. -/
noncomputable def hamiltonian : (C.Site → ℂ) →ₗ[ℂ] (C.Site → ℂ) where
  toFun ψ x := ∑ᶠ y, T.matrixElement x y * ψ y
  map_add' ψ φ := by
    ext x
    simp only [Pi.add_apply, mul_add]
    exact finsum_add_distrib (T.hasFiniteSupport_matrixElement_mul x ψ)
      (T.hasFiniteSupport_matrixElement_mul x φ)
  map_smul' c ψ := by
    ext x
    simp [mul_finsum, mul_left_comm]

/-- The Hamiltonian applied to a wave function is, at each site, the sum over all sites of the
matrix elements times the amplitudes of the wave function. -/
lemma hamiltonian_apply (ψ : C.Site → ℂ) (x : C.Site) :
    T.hamiltonian ψ x = ∑ᶠ y, T.matrixElement x y * ψ y := rfl

/-- The Hamiltonian takes the state localised on one site to the state whose amplitudes are the
matrix elements with that site. -/
lemma hamiltonian_single [DecidableEq C.Site] (x y : C.Site) :
    T.hamiltonian (Pi.single y 1) x = T.matrixElement x y := by
  rw [hamiltonian_apply, finsum_eq_single _ y fun z hz => by simp [hz]]
  simp

/-! ## C. Translation symmetry -/

/-- The Hamiltonian commutes with the translations of the crystal. -/
lemma hamiltonian_comp_vadd (ψ : C.Site → ℂ) (a : G) (x : C.Site) :
    T.hamiltonian (fun y => ψ (a +ᵥ y)) x = T.hamiltonian ψ (a +ᵥ x) := by
  rw [hamiltonian_apply, hamiltonian_apply,
    ← finsum_comp_equiv (AddAction.toPerm a) (f := fun y => T.matrixElement (a +ᵥ x) y * ψ y)]
  simp [T.matrixElement_vadd]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (R : Embedding C E)

/-- The Hamiltonian takes a Bloch wave to a Bloch wave with the same wave vector. -/
lemma hamiltonian_blochWave_eq_blochWave (k : E) (u : C.UnitCell → ℂ) :
    T.hamiltonian (R.blochWave k u) =
      R.blochWave k fun i => T.hamiltonian (R.blochWave k u) (Site.ref i) := by
  refine R.eq_blochWave_iff.2 fun a x => ?_
  have hψ : (fun y => R.blochWave k u (a +ᵥ y)) = (R.blochPhase k a : ℂ) • R.blochWave k u :=
    funext fun y => R.blochWave_vadd k u a y
  rw [← hamiltonian_comp_vadd, hψ, map_smul, Pi.smul_apply, smul_eq_mul]

end TightBindingModel

end Physlib.CondensedMatter.Crystal
