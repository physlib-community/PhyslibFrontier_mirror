/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Killing
public import Mathlib.Algebra.Lie.Prod
public import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Lie.Pi
/-!

# The Killing form of a product of Lie algebras

## i. Overview

In the product `L₁ × L₂` of two Lie algebras the two factors commute with each other, so the
adjoint action of `(x₁, x₂)` is the adjoint action of `x₁` on `L₁` together with that of `x₂` on
`L₂`. The Killing form of the product is therefore the sum of the Killing forms of the factors.
If both of these are non-degenerate, so is that of the product. The same holds for a finite
product `∀ i, L i` of a family of Lie algebras. Mathlib has the Killing form and the product of
Lie algebras, but not this relation between them.

Over a field, a finite-dimensional Lie algebra with non-degenerate Killing form is semisimple.
This is one direction of Cartan's criterion, `LieAlgebra.IsKilling.instSemisimple` in Mathlib. So
a direct sum of such Lie algebras, such as `su(4) ⊕ su(2) ⊕ su(2)`, is semisimple.

## ii. Key results

- `LieAlgebra.killingForm_prod_apply` : the Killing form of a product is the sum of the Killing
  forms of the factors.
- `LieAlgebra.IsKilling.prod` : a product of Lie algebras with non-degenerate Killing forms has
  a non-degenerate Killing form.
- `LieAlgebra.IsKilling.pi` : a finite product of a family of Lie algebras with non-degenerate
  Killing forms has a non-degenerate Killing form.

## iii. Table of contents

- A. The Killing form of a product
- B. The Killing form of a finite product of a family

## iv. References

* Wikipedia contributors, Killing form, section Properties (the Killing form of a direct sum of
  ideals is the direct sum of the Killing forms of the summands).
  <https://en.wikipedia.org/wiki/Killing_form#Properties>. [ref: wikipedia_killing_form]
* Wikipedia contributors, Cartan's criterion, section Cartan's criterion for semisimplicity (in
  characteristic zero, a finite-dimensional Lie algebra is semisimple exactly when its Killing
  form is non-degenerate).
  <https://en.wikipedia.org/wiki/Cartan%27s_criterion#Cartan%27s_criterion_for_semisimplicity>.
  [ref: wikipedia_cartans_criterion]
* J. Dieudonné, On semi-simple Lie algebras, Proc. Amer. Math. Soc. 4 (1953), pages 931–932 (the
  proof that a non-degenerate Killing form makes a Lie algebra a direct sum of simple ones, which
  Mathlib's `LieAlgebra.IsKilling.instSemisimple` follows).
  <https://www.ams.org/proc/1953-004-06/S0002-9939-1953-0059262-6/>. [ref: dieudonne1953]

-/

@[expose] public section

namespace LieAlgebra

variable {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁] [LieRing L₂]
  [LieAlgebra R L₂]

/-!

## A. The Killing form of a product

-/

/-- The adjoint action of an element of a product of Lie algebras acts on each factor by the
  adjoint action of the corresponding component. -/
lemma ad_prod (x : L₁ × L₂) :
    ad R (L₁ × L₂) x = (ad R L₁ x.1).prodMap (ad R L₂ x.2) := rfl

variable [Module.Free R L₁] [Module.Finite R L₁] [Module.Free R L₂] [Module.Finite R L₂]

/-- The Killing form of a product of Lie algebras is the sum of the Killing forms of the
  factors. -/
lemma killingForm_prod_apply (x y : L₁ × L₂) :
    killingForm R (L₁ × L₂) x y = killingForm R L₁ x.1 y.1 + killingForm R L₂ x.2 y.2 := by
  rw [killingForm_apply_apply, killingForm_apply_apply, killingForm_apply_apply, ad_prod, ad_prod,
    LinearMap.prodMap_comp, LinearMap.trace_prodMap']

/-- A product of Lie algebras with non-degenerate Killing forms has a non-degenerate Killing
  form. -/
instance IsKilling.prod [IsKilling R L₁] [IsKilling R L₂] : IsKilling R (L₁ × L₂) where
  killingCompl_top_eq_bot := by
    refine (LieSubmodule.eq_bot_iff _).mpr fun x hx => ?_
    rw [LieIdeal.mem_killingCompl] at hx
    have h₁ : x.1 ∈ LinearMap.ker (killingForm R L₁) := LinearMap.ext fun y => by
      rw [LieModule.traceForm_comm]
      simpa [killingForm_prod_apply] using hx (y, 0) (LieSubmodule.mem_top _)
    have h₂ : x.2 ∈ LinearMap.ker (killingForm R L₂) := LinearMap.ext fun y => by
      rw [LieModule.traceForm_comm]
      simpa [killingForm_prod_apply] using hx (0, y) (LieSubmodule.mem_top _)
    rw [ker_killingForm_eq_bot, Submodule.mem_bot] at h₁ h₂
    exact Prod.ext h₁ h₂

/-!

## B. The Killing form of a finite product of a family

-/

section Pi

variable {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra R (L i)] [Finite ι]
  [∀ i, Module.Free R (L i)] [∀ i, Module.Finite R (L i)]

/-- Pairing with an element of one factor of a product of Lie algebras, the Killing form of the
  product is the Killing form of that factor. -/
lemma killingForm_pi_single [DecidableEq ι] (x : ∀ i, L i) (i : ι) (y : L i) :
    killingForm R (∀ i, L i) x (Pi.single i y) = killingForm R (L i) (x i) y := by
  have h : ad R (∀ i, L i) x ∘ₗ ad R (∀ i, L i) (Pi.single i y) =
      LinearMap.single R L i ∘ₗ ((ad R (L i) (x i) ∘ₗ ad R (L i) y) ∘ₗ LinearMap.proj i) := by
    refine LinearMap.ext fun z => funext fun j => ?_
    by_cases hj : j = i
    · subst hj
      simp
    · simp [hj]
  rw [killingForm_apply_apply, killingForm_apply_apply, h, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, LinearMap.proj_comp_single_same, LinearMap.comp_id]

/-- A finite product of Lie algebras with non-degenerate Killing forms has a non-degenerate Killing
  form. -/
instance IsKilling.pi [∀ i, IsKilling R (L i)] : IsKilling R (∀ i, L i) where
  killingCompl_top_eq_bot := by
    classical
    refine (LieSubmodule.eq_bot_iff _).mpr fun x hx => funext fun i => ?_
    rw [LieIdeal.mem_killingCompl] at hx
    have h : x i ∈ LinearMap.ker (killingForm R (L i)) := LinearMap.ext fun y => by
      rw [← killingForm_pi_single, LieModule.traceForm_comm]
      exact hx (Pi.single i y) (LieSubmodule.mem_top _)
    rwa [ker_killingForm_eq_bot, Submodule.mem_bot] at h

end Pi

end LieAlgebra
