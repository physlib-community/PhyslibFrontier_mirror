/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Relativity.Poincare.InducedUnitaryRepresentationSpin
/-!

# Scalar wave functions and spin `0` wave functions of a massive particle

## i. Overview

A massive particle of spin zero has a single spin state. Its one-particle states can be written
with complex wave functions, the space of `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZero`. They
can also be written as the case `n = 0` of the states of spin `n / 2`, the space of
`Lorentz.ISL2C.inducedUnitaryRepresentationSpin`, with wave functions taking values in `ℂ¹`. Here
`c` is the speed of light and `ℏ` is the reduced Planck constant.

The two descriptions give the same particle. The equivalence
`Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm` applies the unitary equivalence
`Lorentz.Vector.spinZeroEquiv` of the spin spaces `ℂ` and `ℂ¹` at each momentum. It commutes with
every Poincaré transformation and keeps the norm of every state. Operators built on one description,
such as parity and time reversal, can be compared with those built on the other through it.

## ii. Key results

- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv` : the equivalence of the scalar and the
  spin `0` descriptions of a massive spin-zero particle.
- `Lorentz.ISL2C.coeFn_inducedUnitaryRepresentationSpinZeroEquiv` : at almost every momentum it
  turns the complex amplitude into the spin state of `ℂ¹` with that component.
- `Lorentz.ISL2C.inducedUnitaryRepresentationSpinZeroEquiv_inducedUnitaryRepresentationSpinZero` :
  it commutes with every Poincaré transformation.
- `Lorentz.ISL2C.norm_inducedUnitaryRepresentationSpinZeroEquiv` : it keeps the norm of every state.

## iii. Table of contents

- A. The equivalence
- B. Poincaré transformations and unitarity

## iv. References

* Bekaert and Boulanger, The unitary representations of the Poincaré group in any spacetime
  dimension, section 3.2, massive representations and their little group.
  <https://ar5iv.labs.arxiv.org/html/hep-th/0611263#S3.SS2>. [ref: bekaert2006_poincare]
* E. P. Wigner, On Unitary Representations of the Inhomogeneous Lorentz Group, Annals Math. 40
  (1939), section 6, part B, p. 191. Representations with the same momentum orbit and equivalent
  representations of the little group are equivalent.
  <https://archive.org/details/sim_annals-of-mathematics_1939-01_40_1/page/191>.
  [ref: wigner_1939]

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

/-- The equivalence of the two descriptions of a particle of positive mass `m` and spin zero. Here
`c` is the speed of light and `ℏ` is the reduced Planck constant. It sends a state with complex
wave function to the state of spin `0` whose wave function takes values in `ℂ¹`, with the same
component at each momentum. -/
def inducedUnitaryRepresentationSpinZeroEquiv :
    (inducedUnitaryRepresentationSpinZero ℏ c hm).Equiv
      (inducedUnitaryRepresentationSpin ℏ c hm 0) :=
  inducedUnitaryRepresentationCongr ℏ (standardBoost c hm) (measurable_coe_standardBoost hm)
    (spinZeroEquiv c m) (norm_spinZeroEquiv_apply c m) continuous_snd (fun _ _ => rfl)
    continuous_spinRepresentation_apply (norm_spinRepresentation_apply hm.ne') μₘ

/-- At almost every four-momentum `k`, the equivalence of the scalar and the spin `0` descriptions
of a massive spin-zero particle turns the complex amplitude of a state into the spin state of `ℂ¹`
with that component. -/
lemma coeFn_inducedUnitaryRepresentationSpinZeroEquiv (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f =ᵐ[μₘ] fun k => spinZeroEquiv c m (f k) :=
  coeFn_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f

/-!

## B. Poincaré transformations and unitarity

-/

/-- The equivalence of the scalar and the spin `0` descriptions of a massive spin-zero particle
commutes with every Poincaré transformation. -/
lemma inducedUnitaryRepresentationSpinZeroEquiv_inducedUnitaryRepresentationSpinZero (g : ISL2C)
    (f : Lp ℂ 2 μₘ) :
    inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm
        (inducedUnitaryRepresentationSpinZero ℏ c hm g f) =
      inducedUnitaryRepresentationSpin ℏ c hm 0 g
        (inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f) :=
  (inducedUnitaryRepresentationSpin_zero_inducedUnitaryRepresentationCongr ℏ c hm g f).symm

/-- The equivalence of the scalar and the spin `0` descriptions of a massive spin-zero particle
keeps the norm of every state. -/
lemma norm_inducedUnitaryRepresentationSpinZeroEquiv (f : Lp ℂ 2 μₘ) :
    ‖inducedUnitaryRepresentationSpinZeroEquiv ℏ c hm f‖ = ‖f‖ :=
  norm_inducedUnitaryRepresentationCongr _ _ _ _ _ _ _ _ _ _ f

end Lorentz.ISL2C
