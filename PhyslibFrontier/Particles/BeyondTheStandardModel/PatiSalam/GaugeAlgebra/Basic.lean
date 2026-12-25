/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.ForMathlib.Algebra.Lie.Killing
public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
/-!

# The gauge algebra of the Pati–Salam model

## i. Overview

The Pati–Salam model unifies quarks and leptons by treating lepton number as a fourth color. Its
gauge group is `SU(4) × SU(2) × SU(2)`, `PatiSalam.GaugeGroupI` in Physlib. The `SU(4)` contains
the color `SU(3)` of the Standard Model. The two `SU(2)` factors act on the left-handed and on
the right-handed fermions. The Lie algebra of this group, the gauge algebra, is
`su(4) ⊕ su(2) ⊕ su(2)`. Allanach, Gripaios and Tooby-Smith call it `ps`.

As for the Standard Model gauge algebra, we use the hermitian presentation of `SULieAlgebra`. A
generator `T` gives the group elements `exp(i θ T)`, and the bracket is `⁅x, y⁆ = i (x y - y x)`.

Each of the three factors is semisimple, so the gauge algebra is semisimple. This is unlike the
Standard Model gauge algebra, with its abelian hypercharge factor `u(1)`.

## ii. Key results

- `PatiSalam.GaugeAlgebra` : the gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` of the Pati–Salam model.
- `PatiSalam.GaugeAlgebra.isSemisimple` : the gauge algebra is semisimple.

## iii. Table of contents

- A. The gauge algebra
- B. The gauge algebra is semisimple

## iv. References

* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.3 (the Pati–Salam
  model), https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS3. [ref: baez_guts_notes]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  the Pati–Salam algebra is written `ps := su(4) ⊕ su(2)^⊕2`,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace PatiSalam

/-!

## A. The gauge algebra

-/

/-- The gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` of the Pati–Salam model, the Lie algebra of the gauge
  group `SU(4) × SU(2) × SU(2)`. Its elements are traceless hermitian `4 × 4` matrices for the four
  colors, and `2 × 2` ones for the left-handed and for the right-handed weak isospin. -/
abbrev GaugeAlgebra : Type := SULieAlgebra 4 ℂ × SULieAlgebra 2 ℂ × SULieAlgebra 2 ℂ

/-!

## B. The gauge algebra is semisimple

The Killing form of each `su(n)` factor is non-degenerate, `SULieAlgebra.isKilling`, and the
Killing form of a direct sum is the sum of the Killing forms of the summands. So the Killing form
of the gauge algebra is non-degenerate, and the gauge algebra is semisimple by Cartan's criterion.

-/

/-- The Pati–Salam gauge algebra `su(4) ⊕ su(2) ⊕ su(2)` is semisimple. -/
lemma GaugeAlgebra.isSemisimple : LieAlgebra.IsSemisimple ℝ GaugeAlgebra := inferInstance

end PatiSalam
