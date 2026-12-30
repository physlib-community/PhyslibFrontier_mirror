/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Gamma5Equiv
public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.SpinOneHalfEquiv
/-!

# Charge conjugation of the spin states of a particle and its antiparticle

## i. Overview

A free spin-1/2 particle of mass parameter `m` and four-momentum `p` has its spin states in the
solutions `Fermion.Dirac.momentumSpaceSolutions c m p` of the Dirac equation in momentum space.
Here `c` is the speed of light. Charge conjugation, `Fermion.Dirac.chargeConjugation`, changes the
sign of the mass term in this equation. So it sends these solutions onto the solutions for the mass
parameter `-m` at the same four-momentum. For positive `m` and `p` on the positive-energy mass
shell, it sends the particle spinors `u(p)` onto the antiparticle spinors `v(p)`. This bijection is
`Fermion.Dirac.chargeConjugationEquiv c m p`. It is antilinear. A complex multiple of a solution
goes to the complex conjugate multiple of its charge conjugate.

Charge conjugation commutes with every spinor transformation induced by `SL(2, ℂ)`. So it
intertwines the spin representation `Fermion.Dirac.littleGroupRep c m p` of the little group of
`p` with the spin representation `Fermion.Dirac.littleGroupRep c (-m) p`. Particle and
antiparticle therefore carry the same spin. Charge conjugation is also compatible with moving
along an orbit by `Fermion.Dirac.littleGroupRepEquiv`. It anticommutes with the chirality `γ⁵`,
written `gamma5`.

Take a nonzero mass `m` and the rest momentum `restMomentum c m`. A solution for the mass
parameter `m` there is the Dirac spinor `(ξ, ξ)` of a spin state `ξ` in `ℂ²`, by
`Fermion.Dirac.spinOneHalfEquiv`. Its charge conjugate has the left-handed component
`-(metricRaw *ᵥ star ξ)` and the dual right-handed component `metricRaw *ᵥ star ξ`. Here
`metricRaw` is the spinor metric and `star ξ` the complex conjugate of `ξ`. The chirality `γ⁵`
then gives back a solution for the mass parameter `m`. Its spin state is the spin flip
`metricRaw *ᵥ star ξ` of `ξ`. So, followed by `γ⁵`, charge conjugation sends the solution of spin
up along the z axis to minus that of spin down.

For a massless particle charge conjugation reverses the chirality. A massless solution of
chirality `s` has helicity `s / 2`. So charge conjugation sends a massless particle of helicity
`s / 2` to one of helicity `-s / 2`. Along the z axis its little group then acts by the helicity
representation `Lorentz.Vector.helicityRepresentation` for the label `s`.

## ii. Key results

- `Fermion.Dirac.chargeConjugationEquiv` : charge conjugation as an antilinear bijection from the
  solutions for the mass parameter `m` to those for `-m`.
- `Fermion.Dirac.chargeConjugationEquiv_littleGroupRep_apply` : it intertwines the spin
  representations of the little group.
- `Fermion.Dirac.chargeConjugationEquiv_littleGroupRepEquiv_apply` : it commutes with moving
  along the orbit.
- `Fermion.Dirac.chargeConjugationEquiv_littleGroupRepGamma5Equiv_apply` : it anticommutes with
  the chirality.
- `littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply` : at rest,
  charge conjugation followed by the chirality sends the solution of a spin state `ξ` to that of
  its spin flip `metricRaw *ᵥ star ξ`. The name is in `Fermion.Dirac`.
- `Fermion.Dirac.coe_littleGroupRep_chargeConjugationEquiv_of_gamma5_apply_eq` : it reverses the
  helicity of a massless particle.

## iii. Table of contents

- A. Charge conjugation of the solutions
- B. The spin representations of particle and antiparticle
- C. The spin flip at rest
- D. Massless solutions: reversal of helicity

## iv. References

* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.6, charge conjugation
  of Dirac spinors, `v(p) = -i γ² (u(p))*`, with the flipped spin state `-i σ² ξ*`.
  [ref: peskin_schroeder_qft]
* Wikipedia contributors, C-symmetry, section Charge conjugation in the chiral basis, for the
  charge conjugate `(-i σ² ψ_R*, i σ² ψ_L*)` of a Dirac spinor in Weyl components.
  <https://en.wikipedia.org/wiki/C-symmetry#Charge_conjugation_in_the_chiral_basis>.
  [ref: wikipedia_c_symmetry]
* Wikipedia contributors, C-symmetry, section Majorana condition, for charge conjugation flipping
  the chirality of solutions of the Dirac equation.
  <https://en.wikipedia.org/wiki/C-symmetry#Majorana_condition>. [ref: wikipedia_c_symmetry]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, for the helicity representations of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open Matrix MatrixGroups Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ} {p : Lorentz.Vector}

/-!

## A. Charge conjugation of the solutions

-/

/-- Charge conjugation as an antilinear bijection between the solutions of the Dirac equation in
momentum space for the mass parameters `m` and `-m`, at the same four-momentum `p`. Here `c` is
the speed of light. For positive `m` and `p` on the positive-energy mass shell, it sends the
particle spinors onto the antiparticle spinors. -/
noncomputable def chargeConjugationEquiv (c : SpeedOfLight) (m : ℝ) (p : Lorentz.Vector) :
    momentumSpaceSolutions c m p ≃ₗ⋆[ℂ] momentumSpaceSolutions c (-m) p where
  toFun u := ⟨chargeConjugation u, chargeConjugation_mem_momentumSpaceSolutions_neg_iff.mpr u.2⟩
  map_add' u v := Subtype.ext (map_add chargeConjugation (u : Dirac) v)
  map_smul' a u := Subtype.ext (map_smulₛₗ chargeConjugation a (u : Dirac))
  invFun v := ⟨chargeConjugation v, by
    simpa only [neg_neg] using chargeConjugation_mem_momentumSpaceSolutions_neg_iff.mpr v.2⟩
  left_inv u := Subtype.ext (chargeConjugation_chargeConjugation u)
  right_inv v := Subtype.ext (chargeConjugation_chargeConjugation v)

@[simp]
lemma coe_chargeConjugationEquiv_apply (u : momentumSpaceSolutions c m p) :
    (chargeConjugationEquiv c m p u : Dirac) = chargeConjugation u := rfl

@[simp]
lemma coe_chargeConjugationEquiv_symm_apply (v : momentumSpaceSolutions c (-m) p) :
    ((chargeConjugationEquiv c m p).symm v : Dirac) = chargeConjugation v := rfl

/-!

## B. The spin representations of particle and antiparticle

-/

/-- Charge conjugation intertwines the spin representations of the little group of the
four-momentum `p` for the mass parameters `m` and `-m`. -/
lemma chargeConjugationEquiv_littleGroupRep_apply
    (B : (MulAction.stabilizer (LorentzGroup.restricted 3) p).comap
      Lorentz.SL2C.toRestrictedLorentzGroup) (u : momentumSpaceSolutions c m p) :
    chargeConjugationEquiv c m p (littleGroupRep c m p B u) =
      littleGroupRep c (-m) p B (chargeConjugationEquiv c m p u) :=
  Subtype.ext (chargeConjugation_rep_apply B.1 u)

/-- Charge conjugation commutes with moving a solution along its orbit by an `SL(2, ℂ)` matrix
`A`. -/
lemma chargeConjugationEquiv_littleGroupRepEquiv_apply (A : SL(2, ℂ))
    (u : momentumSpaceSolutions c m p) :
    chargeConjugationEquiv c m _ (littleGroupRepEquiv c m A p u) =
      littleGroupRepEquiv c (-m) A p (chargeConjugationEquiv c m p u) :=
  Subtype.ext (chargeConjugation_rep_apply A u)

/-- Charge conjugation anticommutes with the chirality on the solutions of the Dirac equation in
momentum space. -/
lemma chargeConjugationEquiv_littleGroupRepGamma5Equiv_apply (u : momentumSpaceSolutions c m p) :
    chargeConjugationEquiv c (-m) p (littleGroupRepGamma5Equiv c m p u) =
      -littleGroupRepGamma5Equiv c (-m) p (chargeConjugationEquiv c m p u) :=
  Subtype.ext (chargeConjugation_gamma5_apply u)

/-- Charge conjugation sends a solution of chirality `a` to one of chirality `-star a`. -/
lemma gamma5_coe_chargeConjugationEquiv_of_gamma5_apply_eq {u : momentumSpaceSolutions c m p}
    {a : ℂ} (hu : gamma5 u = a • (u : Dirac)) :
    gamma5 (chargeConjugationEquiv c m p u : Dirac) =
      -(star a • (chargeConjugationEquiv c m p u : Dirac)) := by
  rw [coe_chargeConjugationEquiv_apply, ← neg_neg (gamma5 _), ← chargeConjugation_gamma5_apply,
    hu, map_smulₛₗ, starRingEnd_apply]

/-!

## C. The spin flip at rest

-/

variable (hm : m ≠ 0)

lemma coe_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply (ξ : EuclideanSpace ℂ (Fin 2)) :
    (chargeConjugationEquiv c m _ ((spinOneHalfEquiv c hm).symm ξ) : Dirac) =
      ⟨⟨-(metricRaw *ᵥ star ξ.ofLp)⟩, ⟨metricRaw *ᵥ star ξ.ofLp⟩⟩ := rfl

/-- At rest, charge conjugation followed by the chirality sends the solution of a spin state to
that of its spin flip, the spinor metric applied to its complex conjugate. -/
lemma littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply
    (ξ : EuclideanSpace ℂ (Fin 2)) :
    (littleGroupRepGamma5Equiv c m _).symm
        (chargeConjugationEquiv c m _ ((spinOneHalfEquiv c hm).symm ξ)) =
      (spinOneHalfEquiv c hm).symm (WithLp.toLp 2 (metricRaw *ᵥ star ξ.ofLp)) := by
  refine Subtype.ext ?_
  rw [coe_littleGroupRepGamma5Equiv_symm_apply,
    coe_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply, gamma5_apply_mk,
    coe_spinOneHalfEquiv_symm_apply, LeftHandedWeyl.neg_mk, neg_neg]

/-- At rest, charge conjugation followed by the chirality acts on spin states as the spin flip,
the spinor metric applied to the complex conjugate of the spin state. -/
lemma spinOneHalfEquiv_littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_apply
    (u : momentumSpaceSolutions c m (restMomentum c m)) :
    spinOneHalfEquiv c hm
        ((littleGroupRepGamma5Equiv c m _).symm (chargeConjugationEquiv c m _ u)) =
      WithLp.toLp 2 (metricRaw *ᵥ star (spinOneHalfEquiv c hm u).ofLp) := by
  conv_lhs => rw [← (spinOneHalfEquiv c hm).symm_apply_apply u,
    littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply,
    Representation.Equiv.apply_symm_apply]

/-- At rest, charge conjugation followed by the chirality sends the solution of spin up along the
z axis to minus the solution of spin down. -/
lemma littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_single_zero :
    (littleGroupRepGamma5Equiv c m _).symm
        (chargeConjugationEquiv c m _ ((spinOneHalfEquiv c hm).symm (EuclideanSpace.single 0 1))) =
      -(spinOneHalfEquiv c hm).symm (EuclideanSpace.single 1 1) := by
  rw [littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply,
    PiLp.ofLp_single, metricRaw_mulVec_star_single_zero, ← map_neg]
  rfl

/-- At rest, charge conjugation followed by the chirality sends the solution of spin down along the
z axis to the solution of spin up. -/
lemma littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_single_one :
    (littleGroupRepGamma5Equiv c m _).symm
        (chargeConjugationEquiv c m _ ((spinOneHalfEquiv c hm).symm (EuclideanSpace.single 1 1))) =
      (spinOneHalfEquiv c hm).symm (EuclideanSpace.single 0 1) := by
  rw [littleGroupRepGamma5Equiv_symm_chargeConjugationEquiv_spinOneHalfEquiv_symm_apply,
    PiLp.ofLp_single, metricRaw_mulVec_star_single_one]
  rfl

/-!

## D. Massless solutions: reversal of helicity

-/

variable {E : ℝ}

/-- Charge conjugation reverses the helicity of a massless spin one-half particle moving along the
z axis. -/
lemma coe_littleGroupRep_chargeConjugationEquiv_of_gamma5_apply_eq (hE : E ≠ 0) (s : ℤˣ)
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (masslessMomentum c E 2)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2))
    (hu : gamma5 u = ((s : ℤ) : ℂ) • (u : Dirac)) :
    (littleGroupRep c (-0) _ A (chargeConjugationEquiv c 0 _ u) : Dirac) =
      helicityRepresentation c hE (s : ℤ) A 1 • (chargeConjugationEquiv c 0 _ u : Dirac) := by
  rw [← chargeConjugationEquiv_littleGroupRep_apply, coe_chargeConjugationEquiv_apply,
    coe_chargeConjugationEquiv_apply, coe_littleGroupRep_masslessMomentum_apply_of_gamma5_apply_eq
      hE s A u hu, map_smulₛₗ, helicityRepresentation_apply, helicityRepresentation_apply, mul_one,
    mul_one, map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, _root_.inv_zpow', neg_neg]

end Dirac

end Fermion
