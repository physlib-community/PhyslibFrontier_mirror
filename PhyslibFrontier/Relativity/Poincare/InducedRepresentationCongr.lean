/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedRepresentation
/-!

# Equivalent spin representations induce equivalent representations

## i. Overview

Wigner's induced representation `Lorentz.ISL2C.inducedRepresentation` describes a relativistic
particle by wave functions on a momentum orbit. Their values are spin states at a reference
momentum `q` of the orbit. The spin is described by a representation `D` of the lifted little
group of `q`.

The same spin can be written in different spin spaces. For a massive particle of spin one-half,
for example, the spin states at rest can be taken as the solutions of the Dirac equation at rest,
or as the vectors of `ℂ²`. An equivalence `e` of two spin representations `D` and `D'` is a
linear bijection of their spin spaces that commutes with the little group.

Applying `e` to the spin state at each momentum turns wave functions for `D` into wave functions
for `D'`. This map commutes with every Poincaré transformation, since a Poincaré transformation
acts on the spin only through the little group. So equivalent spin representations describe the
same particle. The map
`Lorentz.ISL2C.inducedRepresentationCongr ℏ L e` is this equivalence of induced representations,
with `ℏ` the reduced Planck constant and `L` the standard Lorentz transformations. It is
compatible with composing spin equivalences and with changing the standard transformations.

## ii. Key results

- `Lorentz.ISL2C.inducedRepresentationCongr` : equivalent spin representations induce equivalent
  representations of `ISL(2, ℂ)`.
- `Lorentz.ISL2C.inducedRepresentationCongr_trans` : the induced equivalences compose.
- `Lorentz.ISL2C.inducedRepresentationEquiv_trans_inducedRepresentationCongr` : they commute with
  changing the standard transformations.
- `Lorentz.ISL2C.support_inducedRepresentationCongr` : the momenta at which the wave function is
  nonzero do not change.

## iii. Table of contents

- A. The induced equivalence
- B. Composition and changes of standard transformations

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.1, equations (10)–(13), the induced representation, which is built from
  the representation of the little group alone.
  <https://arxiv.org/pdf/hep-th/0611263#page=10>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 191. Representations with the same momentum orbit and equivalent
  representations of the little group are equivalent.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/191>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Lorentz.ISL2C

open MatrixGroups SL2C LorentzGroup

variable {V V' V'' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
  [AddCommGroup V''] [Module ℂ V''] {q : Vector 3}

/-!

## A. The induced equivalence

-/

/-- Equivalent spin representations induce equivalent representations of `ISL(2, ℂ)`. Here `e`
is an equivalence of the spin representations `D` and `D'` of the lifted little group of the
reference momentum `q`. The induced equivalence applies `e` to the spin state of the wave function
at each momentum. Here `ℏ` is the reduced Planck constant and `L` the standard Lorentz
transformations. It commutes with every Poincaré transformation, because `e` commutes with the
Wigner element. -/
noncomputable def inducedRepresentationCongr (ℏ : ℝ) (L : StandardLorentzTransformation q)
    {D : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V}
    {D' : Representation ℂ
      ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V'}
    (e : D.Equiv D') :
    (inducedRepresentation ℏ L D).Equiv (inducedRepresentation ℏ L D') :=
  Representation.Equiv.mk
    { toFun ψ k := e (ψ k)
      invFun ψ k := e.symm (ψ k)
      map_add' ψ φ := funext fun k => map_add e _ _
      map_smul' a ψ := funext fun k => map_smul e _ _
      left_inv ψ := funext fun k => e.symm_apply_apply (ψ k)
      right_inv ψ := funext fun k => e.apply_symm_apply (ψ k) }
    (fun g => by
      refine LinearMap.ext fun ψ => funext fun k => ?_
      simp only [LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
        inducedRepresentation_apply, map_smul]
      exact congrArg _ (Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ _))

variable (ℏ : ℝ) (L : StandardLorentzTransformation q)
  {D : Representation ℂ ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V}
  {D' : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V'}
  {D'' : Representation ℂ
    ((MulAction.stabilizer (restricted 3) q).comap toRestrictedLorentzGroup) V''}

/-- The induced equivalence applies the spin equivalence `e` to the spin state of the wave
function at each momentum `k`. -/
lemma inducedRepresentationCongr_apply (e : D.Equiv D') (ψ : MulAction.orbit (restricted 3) q → V)
    (k : MulAction.orbit (restricted 3) q) :
    inducedRepresentationCongr ℏ L e ψ k = e (ψ k) := rfl

/-- The inverse of the induced equivalence is induced by the inverse spin equivalence. -/
lemma inducedRepresentationCongr_symm (e : D.Equiv D') :
    (inducedRepresentationCongr ℏ L e).symm = inducedRepresentationCongr ℏ L e.symm := rfl

/-- The induced equivalence commutes with every Poincaré transformation `g`. Here `e` is an
equivalence of the spin representations `D` and `D'` of the lifted little group. Mapping a wave
function's spin states by `e` and then transforming it by `g` gives the same as transforming it by
`g` and then mapping its spin states. -/
lemma inducedRepresentationCongr_inducedRepresentation (e : D.Equiv D') (g : ISL2C)
    (ψ : MulAction.orbit (restricted 3) q → V) :
    inducedRepresentationCongr ℏ L e (inducedRepresentation ℏ L D g ψ) =
      inducedRepresentation ℏ L D' g (inducedRepresentationCongr ℏ L e ψ) :=
  Representation.IntertwiningMap.isIntertwining _ _
    (inducedRepresentationCongr ℏ L e).toIntertwiningMap g ψ

/-- Mapping the spin states does not change the momenta at which the wave function is nonzero,
since a spin equivalence is a bijection. -/
lemma support_inducedRepresentationCongr (e : D.Equiv D')
    (ψ : MulAction.orbit (restricted 3) q → V) :
    Function.support (inducedRepresentationCongr ℏ L e ψ) = Function.support ψ := by
  ext k
  rw [Function.mem_support, Function.mem_support, inducedRepresentationCongr_apply, Ne,
    map_eq_zero_iff e e.toLinearEquiv.injective]

/-!

## B. Composition and changes of standard transformations

-/

/-- The identity spin equivalence induces the identity. -/
@[simp]
lemma inducedRepresentationCongr_refl :
    inducedRepresentationCongr ℏ L (Representation.Equiv.refl D) =
      Representation.Equiv.refl _ := rfl

/-- Mapping the spin states by two spin equivalences in turn is the same as mapping them by the
composite spin equivalence. Here `e` is an equivalence of the spin representations `D` and `D'`,
and `e'` an equivalence of `D'` and a third spin representation `D''`. -/
lemma inducedRepresentationCongr_trans (e : D.Equiv D') (e' : D'.Equiv D'') :
    (inducedRepresentationCongr ℏ L e).trans (inducedRepresentationCongr ℏ L e') =
      inducedRepresentationCongr ℏ L (e.trans e') := rfl

/-- Mapping the spin states commutes with changing the standard Lorentz transformations from `L`
to `L'`. The change turns the spin at each momentum by a little-group element, and the spin
equivalence `e` commutes with the little group. -/
lemma inducedRepresentationEquiv_trans_inducedRepresentationCongr (e : D.Equiv D')
    (L' : StandardLorentzTransformation q) :
    (inducedRepresentationEquiv ℏ L D L').trans (inducedRepresentationCongr ℏ L' e) =
      (inducedRepresentationCongr ℏ L e).trans (inducedRepresentationEquiv ℏ L D' L') := by
  ext ψ k
  simp only [Representation.Equiv.trans_apply, inducedRepresentationCongr_apply,
    inducedRepresentationEquiv_apply]
  exact Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap _ _

end Lorentz.ISL2C
