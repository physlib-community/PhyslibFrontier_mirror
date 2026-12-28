/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Basic
/-!

# Massless Dirac spinors as two helicity states

## i. Overview

Take a massless particle of nonzero energy `E` moving along the z axis, with four-momentum
`masslessMomentum c E 2`, where `c` is the speed of light. The solutions of the massless Dirac
equation there are fixed by two complex amplitudes, by
`Fermion.Dirac.momentumSpaceSolutionsMasslessMomentumEquiv`. The first is the amplitude of
helicity `-1 / 2`, the left-handed part. The second is the amplitude of helicity `1 / 2`, the
right-handed part.

The lifted little group multiplies the first amplitude by the helicity phase and the second by its
complex conjugate. So the spin representation `Fermion.Dirac.littleGroupRep` on the massless
solutions is the sum of two one-dimensional helicity representations,
`Lorentz.Vector.helicityRepresentation` for `1` and for `-1`. Here a state of helicity `λ` picks
up the phase `exp(-I λ θ)` under the rotation by the angle `θ` about the direction of motion, with
`I` the imaginary unit. So the label `n` of the helicity representation is minus twice the
helicity. The map `Fermion.Dirac.helicityEquiv c hE`, with `hE` the proof that the energy is
nonzero, is this equivalence of representations.

Wigner's classification describes a massless particle by its helicity. This equivalence says that
a massless Dirac particle is two such particles, of helicity `-1 / 2` and `1 / 2`. The chirality
`γ⁵`, written `gamma5`, tells them apart: it is `-1` on the first amplitude and `1` on the second.

## ii. Key results

- `Fermion.Dirac.helicityEquiv` : the massless solutions along the z axis carry the sum of the
  helicity representations for `1` and `-1`.
- `Fermion.Dirac.gamma5_coe_helicityEquiv_symm_apply` : the chirality changes the sign of the
  amplitude of helicity `-1 / 2` and keeps the amplitude of helicity `1 / 2`.

## iii. Table of contents

- A. The equivalence with the two helicity representations
- B. Helicity and chirality

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, for the helicity representations of the massless little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]
* Wikipedia, Weyl equation, subsection Helicity, for the left-handed massless spinor having
  helicity `-1 / 2` and the right-handed one `1 / 2`.
  <https://en.wikipedia.org/wiki/Weyl_equation#Helicity>. [ref: wikipedia_weyl_equation]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, pp. 197–198. When the translations of the Euclidean group act
  trivially, the massless representations are labelled by an integer or a half integer. The
  massless Dirac equation is given as an example.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The equivalence with the two helicity representations

-/

/-- The massless solutions of the Dirac equation along the z axis carry the sum of two helicity
representations. Here `E` is the nonzero energy and `c` the speed of light. The equivalence sends
a solution to its two helicity amplitudes. The amplitude of helicity `-1 / 2` carries the helicity
representation for `1`. The amplitude of helicity `1 / 2` carries the helicity representation for
`-1`. -/
noncomputable def helicityEquiv (c : SpeedOfLight) (hE : E ≠ 0) :
    (littleGroupRep c 0 (masslessMomentum c E 2)).Equiv
      ((helicityRepresentation c hE 1).prod (helicityRepresentation c hE (-1))) :=
  Representation.Equiv.mk (momentumSpaceSolutionsMasslessMomentumEquiv c hE)
    (fun A => LinearMap.ext fun u => by
      rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        momentumSpaceSolutionsMasslessMomentumEquiv_littleGroupRep_apply hE,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Representation.prod_apply_apply,
        helicityRepresentation_apply, helicityRepresentation_apply, zpow_one, zpow_neg_one,
        Complex.star_def, ← Circle.coe_inv_eq_conj, Circle.coe_inv])

variable (hE : E ≠ 0)

/-- The two helicity amplitudes of a massless solution along the z axis. The first is the
spin-down component of its left-handed spinor. The second is the spin-up component of its dual
right-handed spinor. -/
@[simp]
lemma helicityEquiv_apply (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    helicityEquiv c hE u = (u.1.left.val 1, u.1.dualRight.val 0) := rfl

/-- The massless solution along the z axis with helicity amplitudes `a`. Its left-handed spinor is
`a.1 • basis 1` and its dual right-handed spinor is `a.2 • basis 0`. -/
@[simp]
lemma coe_helicityEquiv_symm_apply (a : ℂ × ℂ) :
    ((helicityEquiv c hE).symm a : Dirac) =
      ⟨a.1 • LeftHandedWeyl.basis 1, a.2 • DualRightHandedWeyl.basis 0⟩ := rfl

/-- An element `A` of the little group acts on the helicity amplitudes by phases. It multiplies the
amplitude of helicity `-1 / 2` by the helicity phase of `A`. It multiplies the amplitude of
helicity `1 / 2` by the inverse of this phase. -/
lemma helicityEquiv_littleGroupRep_apply
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (masslessMomentum c E 2)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c 0 (masslessMomentum c E 2)) :
    helicityEquiv c hE (littleGroupRep c 0 _ A u) =
      ((helicityPhase c hE A : ℂ) * (helicityEquiv c hE u).1,
        (helicityPhase c hE A : ℂ) ^ (-1 : ℤ) * (helicityEquiv c hE u).2) := by
  refine (Representation.IntertwiningMap.isIntertwining _ _
    (helicityEquiv c hE).toIntertwiningMap A u).trans ?_
  rw [Representation.prod_apply_apply, helicityRepresentation_apply,
    helicityRepresentation_apply, zpow_one]
  rfl

/-!

## B. Helicity and chirality

-/

/-- The chirality `γ⁵`, written `gamma5`, of a massless solution along the z axis in terms of its
helicity amplitudes `a`. It changes the sign of the amplitude of helicity `-1 / 2`, the
left-handed part. It keeps the amplitude of helicity `1 / 2`, the right-handed part. So the
helicity is half the chirality. -/
lemma gamma5_coe_helicityEquiv_symm_apply (a : ℂ × ℂ) :
    gamma5 ((helicityEquiv c hE).symm a) = (helicityEquiv c hE).symm (-a.1, a.2) := by
  rw [coe_helicityEquiv_symm_apply, coe_helicityEquiv_symm_apply, gamma5_apply_mk]
  exact congrArg₂ Dirac.mk (neg_smul a.1 _).symm rfl

end Dirac

end Fermion
