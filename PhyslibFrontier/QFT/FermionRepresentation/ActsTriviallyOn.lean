/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.Prod
public import PhyslibFrontier.QFT.FermionRepresentation.Trivial
/-!

# Fermions that a gauge algebra does not act on

## i. Overview

A gauge algebra acts trivially on a fermion when no generator acts on it, so that the row and the
column of the fermion vanish in every representation matrix. Such a fermion is a gauge singlet.
For example, the Georgi–Glashow algebra `su(5)` does not act on the right-handed neutrino. Since
each representation matrix is hermitian, it is enough that the row of the fermion vanishes.

When two gauge algebras act on separate sets of fermions, each acts trivially on the fermions of
the other set. So the direct sum of two actions acts trivially on the fermions of either set on
which that action does.

## ii. Key results

- `FermionRepresentation.ActsTriviallyOn` : a gauge algebra acts trivially on a set of fermions.
- `FermionRepresentation.ActsTriviallyOn.representationMatrix_eq_zero_of_mem_right` : no generator
  takes a fermion to one on which the gauge algebra acts trivially.
- `FermionRepresentation.ActsTriviallyOn.directSum` and
  `FermionRepresentation.ActsTriviallyOn.prod` : the direct sum of two actions, and of two algebras
  acting on separate sets of fermions.

## iii. Table of contents

- A. Acting trivially on a set of fermions
- B. Direct sums

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the fermions include three Standard Model singlets,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L'] {n m : ℕ}

/-!

## A. Acting trivially on a set of fermions

-/

/-- A gauge algebra acts trivially on a set `s` of fermions when no generator acts on any fermion
  of `s`. That is, the row of each of these fermions in every representation matrix is zero. -/
def ActsTriviallyOn (R : FermionRepresentation L n) (s : Set (Fin n)) : Prop :=
  ∀ a, ∀ i ∈ s, ∀ j, R.representationMatrix a i j = 0

variable {R : FermionRepresentation L n} {s : Set (Fin n)}

/-- No generator takes a fermion to one on which the gauge algebra acts trivially. -/
lemma ActsTriviallyOn.representationMatrix_eq_zero_of_mem_right (h : R.ActsTriviallyOn s) (a : L)
    (i : Fin n) {j : Fin n} (hj : j ∈ s) : R.representationMatrix a i j = 0 := by
  rw [← star_representationMatrix R a, Matrix.star_apply, h a j hj i, star_zero]

/-- A gauge algebra acts trivially on a subset of the fermions it acts trivially on. -/
lemma ActsTriviallyOn.mono (h : R.ActsTriviallyOn s) {t : Set (Fin n)} (ht : t ⊆ s) :
    R.ActsTriviallyOn t := fun a i hi j => h a i (ht hi) j

/-- A gauge algebra acting through a map into a second gauge algebra acts trivially on every
  fermion on which the second one does. -/
lemma ActsTriviallyOn.comp (h : R.ActsTriviallyOn s) (f : L' →ₗ⁅ℝ⁆ L) :
    (R.comp f).ActsTriviallyOn s := fun a i hi j => h (f a) i hi j

/-!

## B. Direct sums

-/

/-- If a gauge algebra acts on two sets of fermions, and acts trivially on some fermions of each,
  then it acts trivially on those fermions in the two sets put together. -/
lemma ActsTriviallyOn.directSum {R' : FermionRepresentation L m} {s' : Set (Fin m)}
    (h : R.ActsTriviallyOn s) (h' : R'.ActsTriviallyOn s') :
    (R.directSum R').ActsTriviallyOn (Fin.castAdd m '' s ∪ Fin.natAdd n '' s') := by
  intro a i hi j
  rcases hi with ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [representationMatrix_directSum_castAdd_castAdd, h a i hi j]
  · rw [representationMatrix_directSum_castAdd_natAdd]
  · rw [representationMatrix_directSum_natAdd_castAdd]
  · rw [representationMatrix_directSum_natAdd_natAdd, h' a i hi j]

/-- If two gauge algebras act on separate sets of fermions, and each acts trivially on a set of
  fermions of its own, then the direct sum of the gauge algebras acts trivially on these fermions
  of the two sets together. -/
lemma ActsTriviallyOn.prod {R' : FermionRepresentation L' m} {s' : Set (Fin m)}
    (h : R.ActsTriviallyOn s) (h' : R'.ActsTriviallyOn s') :
    (R.prod R').ActsTriviallyOn (Fin.castAdd m '' s ∪ Fin.natAdd n '' s') :=
  (h.comp (LieHom.fst ℝ L L')).directSum (h'.comp (LieHom.snd ℝ L L'))

end FermionRepresentation
