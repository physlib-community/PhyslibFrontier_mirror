/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import PhyslibFrontier.QFT.FermionRepresentation.Comp
public import PhyslibFrontier.QFT.FermionRepresentation.DirectSum
/-!

# Two gauge algebras acting on separate sets of fermions

## i. Overview

Two gauge algebras can each act on its own set of fermions. Suppose `L` acts on `n` Weyl fermions
by `R`, and `L'` acts on another `m` Weyl fermions by `R'`. Then the direct sum `L ⊕ L'` acts on
all `n + m` fermions. The first `n` are in `R` and are singlets of `L'`. The last `m` are in `R'`
and are singlets of `L`. Physicists write this representation `(R, 1) ⊕ (1, R')`. In Lean it is
`R.prod R'`, and the direct sum of Lie algebras `L ⊕ L'` is the product `L × L'`.

An example is `so(10) ⊕ su(5)` acting on two generations of fermions, with each summand acting
on one generation only. It is one of the algebras Allanach, Gripaios and Tooby-Smith find for two
generations.

A generator `a` of `L ⊕ L'` is a pair of a generator `a.1` of `L` and a generator `a.2` of `L'`.
It acts by the block-diagonal matrix with blocks `R.representationMatrix a.1` and
`R'.representationMatrix a.2`. No triangle diagram mixes the two sets of fermions. So the cubic
anomaly is that of `R` plus that of `R'`, and there are no mixed anomalies between `L` and `L'`.

## ii. Key results

- `FermionRepresentation.prod` : the representation `(R, 1) ⊕ (1, R')` of `L ⊕ L'`.
- `FermionRepresentation.cubicAnomaly_prod` : its cubic anomaly is that of `R` plus that of `R'`.
- `FermionRepresentation.isAnomalyFree_prod_iff` : it is anomaly free exactly when `R` and `R'`
  are.
- `FermionRepresentation.representationMatrix_prod_eq_zero_iff` : a generator acts trivially
  exactly when each of its two components does.
- `FermionRepresentation.injective_toLieHom_prod` : it is faithful when `R` and `R'` are.

## iii. Table of contents

- A. The representation `(R, 1) ⊕ (1, R')`
- B. The cubic anomaly
- C. Faithfulness

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2,
  Section I, where `so(10) ⊕ su(5)` acts on two generations with each summand acting on one,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace FermionRepresentation

variable {L L' : Type*} [LieRing L] [LieAlgebra ℝ L] [LieRing L'] [LieAlgebra ℝ L'] {n m : ℕ}

/-!

## A. The representation `(R, 1) ⊕ (1, R')`

Each gauge algebra acts through the projection of `L × L'` onto it. The two sets of fermions are
then put together with `FermionRepresentation.directSum`.

-/

/-- The representation `(R, 1) ⊕ (1, R')` of the direct sum `L × L'` of two gauge algebras, built
  from a representation `R` of `L` on `n` Weyl fermions and a representation `R'` of `L'` on
  another `m`. The gauge algebra `L` acts on the first `n` fermions only, and `L'` on the last
  `m` only. -/
noncomputable def prod (R : FermionRepresentation L n) (R' : FermionRepresentation L' m) :
    FermionRepresentation (L × L') (n + m) :=
  (R.comp (LieHom.fst ℝ L L')).directSum (R'.comp (LieHom.snd ℝ L L'))

/-- The direct sum of two gauge algebras acts on the first set of fermions through its first
  summand and on the second set through its second summand. -/
lemma prod_eq_directSum (R : FermionRepresentation L n) (R' : FermionRepresentation L' m) :
    R.prod R' = (R.comp (LieHom.fst ℝ L L')).directSum (R'.comp (LieHom.snd ℝ L L')) := rfl

/-- For representations `R` of `L` and `R'` of `L'` on separate sets of fermions, a generator `a`
  of `L × L'` acts by the block-diagonal matrix with blocks `R.representationMatrix a.1` and
  `R'.representationMatrix a.2`. -/
lemma representationMatrix_prod (R : FermionRepresentation L n) (R' : FermionRepresentation L' m)
    (a : L × L') :
    (R.prod R').representationMatrix a = Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (R.representationMatrix a.1) 0 0 (R'.representationMatrix a.2)) := rfl

/-- For two gauge algebras acting on separate sets of fermions, a generator of their direct sum
  acts trivially on the two sets together exactly when each of its two components acts trivially
  on its own set. -/
lemma representationMatrix_prod_eq_zero_iff (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) (a : L × L') :
    (R.prod R').representationMatrix a = 0 ↔
      R.representationMatrix a.1 = 0 ∧ R'.representationMatrix a.2 = 0 := by
  rw [prod_eq_directSum, representationMatrix_directSum_eq_zero_iff, representationMatrix_comp,
    representationMatrix_comp, LieHom.fst_apply, LieHom.snd_apply]

/-- A gauge algebra `K` mapped into `L × L'` by `f.prod g` acts on the first set of fermions by
  the representation `R` of `L` through `f`, and on the second set by the representation `R'` of
  `L'` through `g`. -/
lemma prod_comp_prod {K : Type*} [LieRing K] [LieAlgebra ℝ K] (R : FermionRepresentation L n)
    (R' : FermionRepresentation L' m) (f : K →ₗ⁅ℝ⁆ L) (g : K →ₗ⁅ℝ⁆ L') :
    (R.prod R').comp (f.prod g) = (R.comp f).directSum (R'.comp g) := rfl

/-!

## B. The cubic anomaly

-/

/-- For representations `R` of `L` and `R'` of `L'` on separate sets of fermions, the cubic anomaly
  of the generators `a`, `b`, `c` of `L × L'` is that of `R` on their components `a.1`, `b.1`,
  `c.1` plus that of `R'` on `a.2`, `b.2`, `c.2`. -/
@[simp]
lemma cubicAnomaly_prod (R : FermionRepresentation L n) (R' : FermionRepresentation L' m)
    (a b c : L × L') :
    (R.prod R').cubicAnomaly a b c = R.cubicAnomaly a.1 b.1 c.1 + R'.cubicAnomaly a.2 b.2 c.2 := by
  rw [prod_eq_directSum, cubicAnomaly_directSum, cubicAnomaly_comp, cubicAnomaly_comp]
  rfl

/-- Two gauge algebras, each acting on its own set of fermions, are anomaly free together exactly
  when each is anomaly free on its own set. -/
lemma isAnomalyFree_prod_iff (R : FermionRepresentation L n) (R' : FermionRepresentation L' m) :
    (R.prod R').IsAnomalyFree ↔ R.IsAnomalyFree ∧ R'.IsAnomalyFree := by
  refine ⟨fun h => ⟨fun a b c => ?_, fun a b c => ?_⟩, fun h a b c => ?_⟩
  · simpa using h (a, 0) (b, 0) (c, 0)
  · simpa using h (0, a) (0, b) (0, c)
  · rw [cubicAnomaly_prod, h.1, h.2, add_zero]

/-!

## C. Faithfulness

-/

/-- If two gauge algebras each act faithfully on their own set of fermions, then their direct sum
  acts faithfully on the two sets together. -/
lemma injective_toLieHom_prod {R : FermionRepresentation L n} {R' : FermionRepresentation L' m}
    (hR : Function.Injective R.toLieHom) (hR' : Function.Injective R'.toLieHom) :
    Function.Injective (R.prod R').toLieHom := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hM : (R.prod R').representationMatrix a = 0 := by
    rw [← val_toLieHom, ha]
    rfl
  rw [representationMatrix_prod_eq_zero_iff] at hM
  have h₁ : R.toLieHom a.1 = 0 := Subtype.ext hM.1
  have h₂ : R'.toLieHom a.2 = 0 := Subtype.ext hM.2
  exact Prod.ext (hR (h₁.trans (map_zero _).symm)) (hR' (h₂.trans (map_zero _).symm))

end FermionRepresentation
