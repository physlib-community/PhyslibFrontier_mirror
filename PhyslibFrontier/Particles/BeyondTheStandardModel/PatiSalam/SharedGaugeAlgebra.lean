/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Lie.Killing
public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.Basic
/-!

# Pati–Salam gauge algebras with several factors of each kind

## i. Overview

A Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` has a color factor, a left-handed isospin
factor and a right-handed isospin factor. A theory can have several factors of each kind. Each
generation of fermions then uses one factor of each kind, and different generations can share a
factor or not.

## ii. Key results

- `PatiSalam.SharedGaugeAlgebra` : the gauge algebra with several factors of each kind.
- `PatiSalam.SharedGaugeAlgebra.toGeneration` : the projection onto the Pati–Salam gauge algebra
  of one generation's factors.

## iii. Table of contents

- A. The gauge algebra
- B. The factors of one generation

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, pages 8 to 13,
  Table II, whose rows include algebras `su(4)^⊕a ⊕ su(2)^⊕b` of this kind, for example rows
  145 and 146, https://arxiv.org/pdf/2104.14555v3#page=8 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The gauge algebra

-/

/-- The gauge algebra with one color algebra `su(4)` for each element of `κc`, one left-handed
  isospin algebra `su(2)` for each element of `κl`, and one right-handed isospin algebra `su(2)`
  for each element of `κr`. -/
abbrev SharedGaugeAlgebra (κc κl κr : Type) : Type :=
  (κc → SULieAlgebra 4 ℂ) × (κl → SULieAlgebra 2 ℂ) × (κr → SULieAlgebra 2 ℂ)

namespace SharedGaugeAlgebra

variable {κc κl κr : Type}

/-!

## B. The factors of one generation

-/

/-- The projection of the shared gauge algebra onto the Pati–Salam gauge algebra of generation `f`,
  taking its components in the color, left-handed and right-handed factors `c f`, `l f` and `r f`.
  The maps `c`, `l` and `r` give these three factors for each generation. -/
noncomputable def toGeneration (c : Fin 3 → κc) (l : Fin 3 → κl) (r : Fin 3 → κr) (f : Fin 3) :
    SharedGaugeAlgebra κc κl κr →ₗ⁅ℝ⁆ GaugeAlgebra :=
  ((Pi.evalLieHom ℝ (c f)).comp (LieHom.fst ℝ _ _)).prod
    (((Pi.evalLieHom ℝ (l f)).comp ((LieHom.fst ℝ _ _).comp (LieHom.snd ℝ _ _))).prod
      ((Pi.evalLieHom ℝ (r f)).comp ((LieHom.snd ℝ _ _).comp (LieHom.snd ℝ _ _))))

/-- The projection of the shared gauge algebra onto one generation's Pati–Salam gauge algebra takes
  an element's components in that generation's color, left-handed and right-handed factors. -/
@[simp]
lemma toGeneration_apply (c : Fin 3 → κc) (l : Fin 3 → κl) (r : Fin 3 → κr) (f : Fin 3)
    (x : SharedGaugeAlgebra κc κl κr) :
    toGeneration c l r f x = (x.1 (c f), x.2.1 (l f), x.2.2 (r f)) := rfl

end SharedGaugeAlgebra

end PatiSalam
