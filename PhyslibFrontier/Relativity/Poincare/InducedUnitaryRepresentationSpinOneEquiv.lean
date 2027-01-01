/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpinOne
/-!

# Polarization vectors and spin `1` states of a massive particle

## i. Overview

A massive vector boson, such as the W or Z boson, has three spin states. Its one-particle states
can be written with wave functions whose values are complex polarization vectors in `ℂ³`, the
space of `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOne`. They can also be written as the case
`n = 2` of the states of spin `n / 2`, the space of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`, with wave functions taking values in the spin
states of spin component `1`, `0` and `-1` along the z axis. Here `c` is the speed of light and
`ℏ` is the reduced Planck constant.

The two descriptions give the same particle. The equivalence
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv ℏ c hm` applies the unitary change
`Lorentz.Vector.spinOneEquiv` from Cartesian polarization vectors to spin states at each momentum.
It commutes with every Poincaré transformation and keeps the norm of every state. Operators built
on one description, such as parity and time reversal, can be compared with those built on the
other through it.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv` : the equivalence of the polarization
  vector and the spin `1` descriptions of a massive spin-one particle.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinOneEquiv` : at almost every momentum it
  turns the polarization vector into the corresponding spin state.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinOneEquiv_inducedUnitaryRepresentationSpinOne` :
  it commutes with every Poincaré transformation.
- `Lorentz.ISL2C.norm_inducedUnitaryRepresentationSpinOneEquiv` : it keeps the norm of every state.
- `Lorentz.ISL2C.inner_inducedUnitaryRepresentationSpinOneEquiv` : it keeps every transition
  amplitude.

## iii. Table of contents

- A. The equivalence
- B. Poincaré transformations and unitarity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* Wikipedia, Spherical basis, section "Basis definition", the spherical components of a vector,
  the spin states of a polarization vector.
  <https://en.wikipedia.org/wiki/Spherical_basis#Basis_definition>.
  [ref: wikipedia_spherical_basis]

-/

@[expose] public noncomputable section

namespace Lorentz.ISL2C

open Lorentz.Vector MeasureTheory
open scoped Lorentz.Vector

variable (ℏ : ℝ) (c : SpeedOfLight) {m : ℝ} (hm : 0 < m)

local notation "μₘ" => massiveOrbitMeasure (q := restMomentum c m)
  (lt_of_lt_of_eq (pow_pos (mul_pos hm c.pos) 2)
    (Eq.symm (minkowskiProduct_self_eq_of_mem_massShell (restMomentum_mem_massShell hm))))
  (timeComponent_pos_of_mem_massShell (restMomentum_mem_massShell hm))

/-!

## A. The equivalence

-/

/-- The equivalence of the two descriptions of a particle of positive mass `m` and spin one. Here
`c` is the speed of light and `ℏ` is the reduced Planck constant. It sends a state whose wave
function takes values in complex polarization vectors to the state of spin `1` whose wave function
takes values in the spin states, by the change `spinOneEquiv` at each momentum. -/
def inducedUnitaryRepresentationSpinOneEquiv :
    (inducedUnitaryRepresentationSpinOne ℏ c hm).Equiv
      (inducedUnitaryRepresentationSpin ℏ c hm 2) :=
  inducedUnitaryRepresentationCongr ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (spinOneEquiv c hm.ne') (norm_spinOneEquiv_apply hm.ne')
    (continuous_spinOneRepresentation_apply hm.ne') (norm_spinOneRepresentation_apply hm.ne')
    continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ

/-- At almost every four-momentum `k`, the equivalence of the polarization vector and the spin `1`
descriptions of a massive spin-one particle turns the polarization vector of a state into the
corresponding spin state. -/
lemma coeFn_inducedUnitaryRepresentationSpinOneEquiv (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f =ᵐ[μₘ]
      fun k => spinOneEquiv c hm.ne' (f k) :=
  coeFn_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f

/-!

## B. Poincaré transformations and unitarity

-/

/-- The equivalence of the polarization vector and the spin `1` descriptions of a massive
spin-one particle commutes with every Poincaré transformation. -/
lemma inducedUnitaryRepresentationSpinOneEquiv_inducedUnitaryRepresentationSpinOne (g : ISL2C)
    (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inducedUnitaryRepresentationSpinOneEquiv ℏ c hm
        (inducedUnitaryRepresentationSpinOne ℏ c hm g f) =
      inducedUnitaryRepresentationSpin ℏ c hm 2 g
        (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f) :=
  (inducedUnitaryRepresentationSpin_two_inducedUnitaryRepresentationCongr ℏ c hm g f).symm

/-- The equivalence of the polarization vector and the spin `1` descriptions of a massive
spin-one particle keeps the norm of every state. -/
lemma norm_inducedUnitaryRepresentationSpinOneEquiv (f : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    ‖inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f

/-- The equivalence of the polarization vector and the spin `1` descriptions of a massive
spin-one particle keeps every transition amplitude. -/
lemma inner_inducedUnitaryRepresentationSpinOneEquiv (f f' : Lp (EuclideanSpace ℂ (Fin 3)) 2 μₘ) :
    inner ℂ (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f)
      (inducedUnitaryRepresentationSpinOneEquiv ℏ c hm f') = inner ℂ f f' :=
  inner_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f f'

end Lorentz.ISL2C
