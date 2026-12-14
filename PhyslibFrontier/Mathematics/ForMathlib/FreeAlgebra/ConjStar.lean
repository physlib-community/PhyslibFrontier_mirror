/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.FreeAlgebra
public import Mathlib.Algebra.Star.Basic
/-!

# The conjugate-linear star on a free algebra

## i. Overview

Mathlib's star on `FreeAlgebra R X` reverses products and fixes the generators, and it is
`R`-linear. When the scalars carry their own star, as complex conjugation on `ℂ`, a *-algebra over
`R` needs a star that is instead conjugate-linear: `star (c • a) = star c • star a`. This file
defines that star, `FreeAlgebra.conjStar`. It reverses products, fixes the generators and applies
the star to the coefficients.

It is a ring homomorphism into the opposite ring. It is built with `FreeAlgebra.lift`, using the
opposite ring as an `R`-algebra with `R` acting through its star.

## ii. Key results

- `FreeAlgebra.conjStar` : the conjugate-linear star, as a ring homomorphism into the opposite
  ring.
- `FreeAlgebra.unop_conjStar_unop_conjStar` : applying it twice gives the identity.

## iii. Table of contents

- A. The conjugate-linear star

## iv. References

There are no references for this file.

-/

@[expose] public section

namespace FreeAlgebra

open MulOpposite

variable {R : Type*} [CommSemiring R] [StarRing R] {X : Type*}

/-!

## A. The conjugate-linear star

-/

/-- The opposite ring of the free algebra, with `R` acting through its star. -/
noncomputable abbrev conjOpAlgebra : Algebra R (FreeAlgebra R X)ᵐᵒᵖ :=
  ((algebraMap R (FreeAlgebra R X)ᵐᵒᵖ).comp (starRingEnd R)).toAlgebra'
    fun c x => Algebra.commutes (starRingEnd R c) x

/-- The conjugate-linear star on the free algebra: it reverses products, fixes the generators and
applies the star to the coefficients. -/
noncomputable def conjStar : FreeAlgebra R X →+* (FreeAlgebra R X)ᵐᵒᵖ :=
  letI := conjOpAlgebra (R := R) (X := X); (lift R fun x => op (ι R x)).toRingHom

@[simp]
lemma conjStar_ι (x : X) : conjStar (ι R x) = op (ι R x) := by
  let := conjOpAlgebra (R := R) (X := X)
  exact lift_ι_apply _ _

@[simp]
lemma conjStar_algebraMap (c : R) :
    conjStar (algebraMap R (FreeAlgebra R X) c) =
      op (algebraMap R (FreeAlgebra R X) (starRingEnd R c)) := by
  let := conjOpAlgebra (R := R) (X := X)
  exact (lift R fun x : X => op (ι R x)).commutes c

lemma conjStar_smul (c : R) (a : FreeAlgebra R X) :
    conjStar (c • a) = starRingEnd R c • conjStar a := by
  apply unop_injective
  simp [Algebra.smul_def, Algebra.commutes]

lemma unop_conjStar_unop_conjStar (a : FreeAlgebra R X) :
    (conjStar (conjStar a).unop).unop = a := by
  induction a using FreeAlgebra.induction with
  | grade0 c => simp
  | grade1 x => simp
  | mul a b ha hb => simp [ha, hb]
  | add a b ha hb => simp [ha, hb]

end FreeAlgebra
