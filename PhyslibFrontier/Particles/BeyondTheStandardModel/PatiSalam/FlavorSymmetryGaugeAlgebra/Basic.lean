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
* Wikipedia contributors, Killing form, section Properties (the Killing form of a direct sum of
  ideals is the direct sum of the Killing forms of the summands).
  <https://en.wikipedia.org/wiki/Killing_form#Properties>. [ref: wikipedia_killing_form]
* Wikipedia contributors, Cartan's criterion, section Cartan's criterion for semisimplicity (in
  characteristic zero, a finite-dimensional Lie algebra is semisimple exactly when its Killing
  form is non-degenerate).
  <https://en.wikipedia.org/wiki/Cartan%27s_criterion#Cartan%27s_criterion_for_semisimplicity>.
  [ref: wikipedia_cartans_criterion]
* J. Dieudonné, On semi-simple Lie algebras, Proc. Amer. Math. Soc. 4 (1953), pages 931–932 (the
  proof that a non-degenerate Killing form makes a Lie algebra a direct sum of simple ones, which
  Mathlib follows).
  <https://www.ams.org/proc/1953-004-06/S0002-9939-1953-0059262-6/>. [ref: dieudonne1953]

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
  semisimple, by Cartan's criterion (Dieudonné, On semi-simple Lie algebras, pages 931–932). -/
lemma FlavorSymmetryGaugeAlgebra.isSemisimple :
    LieAlgebra.IsSemisimple ℝ FlavorSymmetryGaugeAlgebra := inferInstance

end PatiSalam
