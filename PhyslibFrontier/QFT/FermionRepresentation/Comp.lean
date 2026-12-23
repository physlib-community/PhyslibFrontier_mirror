/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.QFT.FermionRepresentation.IsAnomalyFree
/-!

# Acting on fermions through a map of gauge algebras

## i. Overview

Let a gauge algebra `L` act on `n` left-handed Weyl fermions, and let `f : L' → L` be a Lie algebra
map from another gauge algebra `L'`. Then `L'` acts on the same fermions, each generator `a`
acting as its image `f a` does. This is the pullback of the representation along `f`, written
`R.comp f`.

For example, pulling back an action of `su(3) ⊕ su(2)` along the projection of the Standard Model
gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` gives an action in which hypercharge acts trivially.
Restricting to a subalgebra, `FermionRepresentation.restrict`, is the pullback along its
inclusion. In the pullback, the cubic anomaly of the generators `a`, `b` and `c` of `L'` is the
cubic anomaly of `f a`, `f b` and `f c` in `R`. So if `R` is anomaly free, so is `R.comp f`.

## ii. Key results

- `FermionRepresentation.comp` : the action `R.comp f` of `L'` on the fermions through
  `f : L' → L`.
- `FermionRepresentation.cubicAnomaly_comp` : the cubic anomaly of `a`, `b` and `c` in `R.comp f`
  is that of `f a`, `f b` and `f c` in `R`.
- `FermionRepresentation.IsAnomalyFree.comp` : if `R` is anomaly free, so is `R.comp f`.

## iii. Table of contents

- A. The pullback along a map of gauge algebras

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section II, Eq. (1), where the Standard Model acts on the fermions through `β ∘ α`,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L'] {n : ℕ}

/-!

## A. The pullback along a map of gauge algebras

-/

/-- The action on the fermions of a gauge algebra `L'` through a Lie algebra map `f : L' → L`:
  each generator `a` of `L'` acts as its image `f a` does in the representation `R` of `L`. -/
noncomputable def comp (R : FermionRepresentation L n) (f : L' →ₗ⁅ℝ⁆ L) :
    FermionRepresentation L' n where
  toLieHom := R.toLieHom.comp f

/-- Acting through a map of gauge algebras `f`, a generator `a` acts by the representation matrix
  of its image `f a`. -/
@[simp]
lemma representationMatrix_comp (R : FermionRepresentation L n) (f : L' →ₗ⁅ℝ⁆ L) (a : L') :
    (R.comp f).representationMatrix a = R.representationMatrix (f a) := rfl

/-- Acting through a map of gauge algebras `f`, the cubic anomaly of the gauge bosons `a`, `b` and
  `c` is that of their images `f a`, `f b` and `f c`. -/
@[simp]
lemma cubicAnomaly_comp (R : FermionRepresentation L n) (f : L' →ₗ⁅ℝ⁆ L) (a b c : L') :
    (R.comp f).cubicAnomaly a b c = R.cubicAnomaly (f a) (f b) (f c) := rfl

/-- If the fermions are anomaly free under `L`, in the representation `R`, they are anomaly free
  under `L'` acting through `f : L' → L`. -/
lemma IsAnomalyFree.comp {R : FermionRepresentation L n} (hR : R.IsAnomalyFree)
    (f : L' →ₗ⁅ℝ⁆ L) : (R.comp f).IsAnomalyFree :=
  fun a b c => hR (f a) (f b) (f c)

/-- Restricting to a subalgebra is acting through its inclusion in the gauge algebra. -/
lemma restrict_eq_comp (R : FermionRepresentation L n) (K : LieSubalgebra ℝ L) :
    R.restrict K = R.comp K.incl := rfl

end FermionRepresentation
