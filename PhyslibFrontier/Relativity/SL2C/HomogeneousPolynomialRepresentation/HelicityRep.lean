/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.SL2C.HomogeneousPolynomialRepresentation.Basic
public import PhyslibFrontier.Relativity.Tensors.RealTensor.MassShell.MasslessMomentum.HelicityRep
/-!

# Helicity in the spin `n / 2` representations

## i. Overview

The spin `n / 2` representation `Lorentz.SL2C.homogeneousPolynomialRepresentation n` acts on the
homogeneous polynomials of degree `n` in two variables `X 0` and `X 1`. In this module we restrict
it to the lifted little group of a massless particle moving along the z axis.

An element `A` of this little group has the matrix entry `A.1.1 0 1 = 0`. So it substitutes
`A.1.1 1 1 • X 1` for `X 1`, and `A.1.1 1 1` is its helicity phase. Hence the little group keeps
the line of the monomial `X 1 ^ n`. It multiplies the amplitude `v` of `v • X 1 ^ n` as the
helicity representation with label `n` does, by the `n`-th power of the helicity phase. This
representation has helicity `-n / 2`. So the line of `X 1 ^ n` holds the massless states of
helicity `-j`, with `j = n / 2` the spin.

## ii. Key results

- `Lorentz.SL2C.homogeneousPolynomialRepresentation_smul_X_one_pow` : the massless little group
  acts on the multiples of `X 1 ^ n` by the helicity representation with label `n`.

## iii. Table of contents

- A. The massless little group

## iv. References

* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 7, part B, pp. 197–198 (the discrete-helicity representations of the massless
  little group, in which the translations of the two-dimensional Euclidean group act trivially).
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/197>.
  [ref: wigner_1939]
* Wikipedia, Representation theory of SU(2), section Action on polynomials, the realization of
  the spin `n / 2` representations on homogeneous polynomials of degree `n` in two variables.
  <https://en.wikipedia.org/wiki/Representation_theory_of_SU(2)#Action_on_polynomials>.
  [ref: wikipedia_representation_theory_of_su2]
* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.3, helicity and infinite-spin representations.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS3>. [ref: bekaert2006_poincare]

-/

@[expose] public section

namespace Lorentz

namespace SL2C

open MatrixGroups MvPolynomial Lorentz.Vector LorentzGroup

variable {c : SpeedOfLight} {E : ℝ}

/-!

## A. The massless little group

-/

/-- Take a massless particle of nonzero energy `E` moving along the z axis, with `c` the speed of
light. Its lifted little group keeps the line of the monomial `X 1 ^ n`. An element `A` of it has
`A.1.1 0 1 = 0`, so it substitutes `A.1.1 1 1 • X 1` for `X 1`. Here `A.1.1 1 1` is its helicity
phase. So `A` multiplies the amplitude `v` of `v • X 1 ^ n` as the helicity representation with
label `n` does. These states have helicity `-n / 2`. -/
lemma homogeneousPolynomialRepresentation_smul_X_one_pow (hE : E ≠ 0) (n : ℕ)
    (A : (MulAction.stabilizer (restricted 3) (masslessMomentum c E (2 : Fin 3))).comap
      toRestrictedLorentzGroup) (v : ℂ) :
    homogeneousPolynomialRepresentation n A (v • ⟨X 1 ^ n, isHomogeneous_X_pow 1 n⟩) =
      helicityRepresentation c hE n A v • ⟨X 1 ^ n, isHomogeneous_X_pow 1 n⟩ := by
  have h := ((mem_comap_stabilizer_masslessMomentum_iff hE A.1).mp A.2).1
  refine Subtype.ext ?_
  rw [map_smul, Submodule.coe_smul, Submodule.coe_smul,
    coe_homogeneousPolynomialRepresentation_apply, map_pow, aeval_X, Fin.sum_univ_two, h,
    zero_smul, zero_add, smul_pow, smul_smul, helicityRepresentation_apply, helicityPhase_apply,
    zpow_natCast, mul_comm]

end SL2C

end Lorentz
