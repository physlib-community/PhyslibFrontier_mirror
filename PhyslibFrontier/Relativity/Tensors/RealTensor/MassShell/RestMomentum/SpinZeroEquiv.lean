/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.RestMomentum.SpinRep
/-!

# Spin zero on `ℂ` and on `ℂ¹`

## i. Overview

A particle of spin zero has a single spin state. The little group of its rest momentum does not
change it. There are two ways to write this in the library. The first takes the spin space `ℂ`
with the trivial representation `Representation.trivial`. The massive scalar one-particle states
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero` are built from it. The second is the case
`n = 0` of the spin `n / 2` representation `Lorentz.Vector.spinRepresentation`, on `ℂ¹`, which is
`EuclideanSpace ℂ (Fin 1)`.

The equivalence `Lorentz.Vector.spinZeroEquiv` sends a complex number `a` to the vector of `ℂ¹`
with the single component `a`. It commutes with the little group, since both representations are
trivial. It also keeps the length of each spin state. So it is a unitary equivalence, and the two
descriptions of spin zero give the same one-particle Hilbert space.

## ii. Key results

- `Lorentz.Vector.spinZeroEquiv` : the trivial representation on `ℂ` is equivalent to the spin
  `0` representation on `ℂ¹`.
- `Lorentz.Vector.norm_spinZeroEquiv_apply` : the equivalence keeps the length of spin states.

## iii. Table of contents

- A. The equivalence
- B. Unitarity

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part A, pp. 193–197 (the trivial spin-zero representation of the massive
  little group of rotations).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/193>.
  [ref: wigner_1939]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Representation theory of SU(2), section Action on polynomials, the spin `n / 2`
  representations, of dimension `n + 1`, on homogeneous polynomials of degree `n`.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]

-/

@[expose] public noncomputable section

namespace Lorentz.Vector

open MatrixGroups SL2C LorentzGroup

variable (c : SpeedOfLight) (m : ℝ)

/-!

## A. The equivalence

-/

/-- The trivial representation on `ℂ` of the lifted little group of the rest momentum is
equivalent to the spin `0` representation on `ℂ¹`. The rest momentum is that of a particle of mass
`m`, with `c` the speed of light. A complex number is sent to the vector of `ℂ¹` with that single
component. -/
def spinZeroEquiv :
    (Representation.trivial ℂ ((MulAction.stabilizer (restricted 3)
      (restMomentum c m : Vector 3)).comap toRestrictedLorentzGroup) ℂ).Equiv
      (spinRepresentation c m 0) :=
  Representation.Equiv.mk
    ((LinearEquiv.funUnique (Fin 1) ℂ ℂ).symm.trans (WithLp.linearEquiv 2 ℂ (Fin 1 → ℂ)).symm)
    (fun A => LinearMap.ext fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, spinRepresentation_zero_apply,
        Representation.trivial_apply])

/-- The spin state of `ℂ¹` given by the complex number `a` has the single component `a`. -/
lemma spinZeroEquiv_apply (a : ℂ) (j : Fin 1) : spinZeroEquiv c m a j = a := rfl

/-- The complex number of a spin state of `ℂ¹` is its single component. -/
lemma spinZeroEquiv_symm_apply (v : EuclideanSpace ℂ (Fin 1)) :
    (spinZeroEquiv c m).symm v = v 0 := rfl

/-!

## B. Unitarity

-/

/-- The equivalence keeps the length of each spin state. So it is a unitary equivalence. -/
lemma norm_spinZeroEquiv_apply (a : ℂ) : ‖spinZeroEquiv c m a‖ = ‖a‖ := by
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, spinZeroEquiv_apply,
    Real.sqrt_sq (norm_nonneg a)]

end Lorentz.Vector
