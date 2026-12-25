/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.Basic
/-!

# The algebra `su(4) ⊕ su(2)^⊕4` of two Pati–Salam generations

## i. Overview

With two generations of fermions, the Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` can be
enlarged by a flavor symmetry. One flavor `su(2)` rotates the two generations of left-handed
fermions into each other. A second flavor `su(2)` does the same for the right-handed fermions.
This gives the algebra `su(4) ⊕ su(2)^⊕4` of Allanach, Gripaios and Tooby-Smith.

The Killing form of each of its five factors is non-degenerate, `SULieAlgebra.isKilling`. So is
that of their direct sum, and the algebra is semisimple by Cartan's criterion. The paper asks this
of every extension of the Standard Model gauge algebra.

## ii. Key results

- `PatiSalam.FlavorSymmetryGaugeAlgebra` : the algebra `su(4) ⊕ su(2)^⊕4`.
- `PatiSalam.FlavorSymmetryGaugeAlgebra.isSemisimple` : the algebra is semisimple.

## iii. Table of contents

- A. The algebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  a flavor symmetry `su(2)^⊕2` of two generations gives the algebra `su(4) ⊕ su(2)^⊕4`,
  https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The algebra

-/

/-- The algebra `su(4) ⊕ su(2)^⊕4` of the Pati–Salam model with two generations and a flavor
  symmetry. Its elements are a traceless hermitian `4 × 4` matrix for the four colors, followed by
  four traceless hermitian `2 × 2` matrices. These are for the left-handed weak isospin, the flavor
  of the left-handed fermions, the right-handed weak isospin and the flavor of the right-handed
  fermions, in this order. -/
abbrev FlavorSymmetryGaugeAlgebra : Type :=
  SULieAlgebra 4 ℂ × SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ

/-- The algebra `su(4) ⊕ su(2)^⊕4` of two Pati–Salam generations with a flavor symmetry is
  semisimple. -/
lemma FlavorSymmetryGaugeAlgebra.isSemisimple :
    LieAlgebra.IsSemisimple ℝ FlavorSymmetryGaugeAlgebra := inferInstance

end PatiSalam
