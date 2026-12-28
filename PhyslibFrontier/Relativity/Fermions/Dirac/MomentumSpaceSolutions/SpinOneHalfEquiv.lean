/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Fermions.Dirac.MomentumSpaceSolutions.LittleGroupRep.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinOneHalfRep
/-!

# Dirac spinors at rest and the two spin states of spin one-half

## i. Overview

There are two descriptions of the spin of a massive particle of spin one-half at rest in this
project. Here `m` is the nonzero mass and `c` the speed of light.

- The solutions of the Dirac equation at the rest momentum,
  `Fermion.Dirac.momentumSpaceSolutions c m (restMomentum c m)`. The lifted little group acts on
  them by `Fermion.Dirac.littleGroupRep`. The plane-wave integral
  `Fermion.Dirac.planeWaveIntegral` turns wave functions with these values into solutions of the
  Dirac equation, if they fall off fast enough at large momenta.
- The vectors of the Hilbert space `ℂ²`, `EuclideanSpace ℂ (Fin 2)`. The lifted little group acts
  on them by matrix multiplication, `Lorentz.Vector.spinOneHalfRepresentation`. Induced with an
  invariant measure, this gives the one-particle Hilbert space
  `Lorentz.ISL2C.inducedUnitaryRepresentationSpin` with `n = 1`.

At rest the Dirac equation says that the left-handed and the dual right-handed components of a
Dirac spinor have the same coordinates. So a solution at rest is `(ξ, ξ)` for a unique two-component
spinor `ξ`. The map `Fermion.Dirac.spinOneHalfEquiv c hm`, with `hm` the proof that the mass is
nonzero, sends the solution to `ξ`. It is an equivalence of the two spin representations: the
little group, `SU(2)`, turns `ξ` by the same matrix in both descriptions. So the two descriptions
describe the same particle. Through `Lorentz.ISL2C.inducedRepresentationCongr`, wave functions on
the orbit with spin states in `ℂ²` become wave functions of Dirac spinors, with the same Poincaré
transformations. This is proved for plain functions on the orbit. The same statement for the
square-integrable wave functions of the one-particle Hilbert space is not proved here.

## ii. Key results

- `Fermion.Dirac.spinOneHalfEquiv` : the solutions of the Dirac equation at rest and the spin
  states in `ℂ²` are equivalent representations of the little group.
- `Fermion.Dirac.coe_spinOneHalfEquiv_symm_apply` : the spin state `ξ` corresponds to the Dirac
  spinor `(ξ, ξ)` at rest.

## iii. Table of contents

- A. The equivalence of the two spin representations

## iv. References

* P. A. M. Dirac, The quantum theory of the electron, Proc. R. Soc. Lond. A 117 (1928), 610–624,
  sections 2–3, eq. (9), p. 615 (the relativistic wave equation of a spin one-half particle and
  its four-component spinor solutions).
  <https://royalsocietypublishing.org/doi/pdf/10.1098/rspa.1928.0023#page=6>. [ref: dirac_1928]
* Peskin and Schroeder, An Introduction to Quantum Field Theory, section 3.3, the solutions
  `u = √m (ξ, ξ)` of the Dirac equation at rest in the chiral basis, with a two-component spinor
  `ξ`. [ref: peskin_schroeder_qft]
* Steane, An introduction to spinors, section VI.A, the Dirac equation in momentum space and its
  solutions. <https://ar5iv.labs.arxiv.org/html/1312.3824#S6.SS1>. [ref: steane2013_spinors]

-/

@[expose] public section

namespace Fermion

namespace Dirac

open MatrixGroups Lorentz.Vector

variable {c : SpeedOfLight} {m : ℝ}

/-!

## A. The equivalence of the two spin representations

-/

/-- For a nonzero mass `m`, the solutions of the Dirac equation at rest and the spin states in
`ℂ²` are equivalent representations of the lifted little group. Here `c` is the speed of light.
The equivalence sends a solution at rest to the coordinates of its left-handed component. The
little group turns both by the same `SU(2)` matrix. -/
noncomputable def spinOneHalfEquiv (c : SpeedOfLight) (hm : m ≠ 0) :
    (littleGroupRep c m (restMomentum c m)).Equiv (spinOneHalfRepresentation c m) :=
  Representation.Equiv.mk
    ((momentumSpaceSolutionsRestMomentumEquiv c hm).trans
      (LeftHandedWeyl.toFin2ℂEquiv.trans (WithLp.linearEquiv 2 ℂ (Fin 2 → ℂ)).symm))
    (fun _ => rfl)

variable (hm : m ≠ 0)

/-- The spin state of a solution at rest has the coordinates of its left-handed component. -/
@[simp]
lemma ofLp_spinOneHalfEquiv_apply (u : momentumSpaceSolutions c m (restMomentum c m)) :
    (spinOneHalfEquiv c hm u).ofLp = (u : Dirac).left.val := rfl

/-- The spin state `ξ` corresponds to the Dirac spinor `(ξ, ξ)` at rest. Both its left-handed and
its dual right-handed components have the coordinates of `ξ`. -/
@[simp]
lemma coe_spinOneHalfEquiv_symm_apply (ξ : EuclideanSpace ℂ (Fin 2)) :
    ((spinOneHalfEquiv c hm).symm ξ : Dirac) = ⟨⟨ξ.ofLp⟩, ⟨ξ.ofLp⟩⟩ := rfl

/-- A little-group matrix turns the spin state of a solution at rest as it turns the solution. -/
lemma spinOneHalfEquiv_littleGroupRep_apply
    (A : (MulAction.stabilizer (LorentzGroup.restricted 3) (restMomentum c m)).comap
      Lorentz.SL2C.toRestrictedLorentzGroup)
    (u : momentumSpaceSolutions c m (restMomentum c m)) :
    spinOneHalfEquiv c hm (littleGroupRep c m _ A u) =
      spinOneHalfRepresentation c m A (spinOneHalfEquiv c hm u) := rfl

end Dirac

end Fermion
