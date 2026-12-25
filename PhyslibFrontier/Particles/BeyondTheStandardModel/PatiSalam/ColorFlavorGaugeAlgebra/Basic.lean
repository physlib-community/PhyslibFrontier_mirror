/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Particles.BeyondTheStandardModel.PatiSalam.GaugeAlgebra.Basic
/-!

# The algebra `su(12) ⊕ su(2) ⊕ su(2)` of three Pati–Salam generations

## i. Overview

In the Pati–Salam model the lepton is the fourth color, and the color algebra is `su(4)`. With
three generations of fermions, the generation can be treated as part of the color as well. A
fermion then has one of `4 · 3 = 12` colors, and the color algebra is `su(12)`. Together with the
left-handed and right-handed weak `su(2)`s this gives the algebra `su(12) ⊕ su(2) ⊕ su(2)`.

Allanach, Gripaios and Tooby-Smith find the algebra `su(4N) ⊕ su(2) ⊕ su(2)` for `N` generations.
For three generations it is row 6 of their Table I, one of the maximal algebras.

The Killing form of each of its three factors is non-degenerate, `SULieAlgebra.isKilling`. So is
that of their direct sum, and the algebra is semisimple by Cartan's criterion.

## ii. Key results

- `PatiSalam.ColorFlavorGaugeAlgebra` : the algebra `su(12) ⊕ su(2) ⊕ su(2)`.
- `PatiSalam.ColorFlavorGaugeAlgebra.isSemisimple` : the algebra is semisimple.

## iii. Table of contents

- A. The algebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 2, where
  the algebra `su(4N) ⊕ su(2)^⊕2` is given for `N` generations, with flavor as the remaining
  `4N - 4` colors, https://arxiv.org/pdf/2104.14555v3#page=2 [ref: allanach_2021_semisimple]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 4,
  Table I, row 6, where `su(12) ⊕ su(2)^⊕2` is listed among the maximal algebras for three
  generations, https://arxiv.org/pdf/2104.14555v3#page=4 [ref: allanach_2021_semisimple]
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

/-- The algebra `su(12) ⊕ su(2) ⊕ su(2)` of the Pati–Salam model with three generations, where
  the four colors and the three generations are combined into twelve colors. Its elements are a
  traceless hermitian `12 × 12` matrix for the twelve colors, and `2 × 2` ones for the left-handed
  and for the right-handed weak isospin. -/
abbrev ColorFlavorGaugeAlgebra : Type := SULieAlgebra 12 ℂ × SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ

/-- The algebra `su(12) ⊕ su(2) ⊕ su(2)` of three Pati–Salam generations is semisimple, by
  Cartan's criterion (Dieudonné, On semi-simple Lie algebras, pages 931–932). -/
lemma ColorFlavorGaugeAlgebra.isSemisimple :
    LieAlgebra.IsSemisimple ℝ ColorFlavorGaugeAlgebra := inferInstance

end PatiSalam
