/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialUnitary.LieAlgebra.KillingForm
/-!

# The gauge algebra of the Georgi–Glashow model

## i. Overview

The Georgi–Glashow model (Georgi and Glashow, 1974) unifies the strong, weak and hypercharge
interactions in the single gauge group `SU(5)`. Its gauge algebra is `su(5)`. We use the hermitian
presentation of `SULieAlgebra`, where a generator `T` gives the group elements `exp(i θ T)`.

The gauge algebra is semisimple. This is unlike the Standard Model gauge algebra, with its abelian
hypercharge factor `u(1)`.

## ii. Key results

- `GeorgiGlashow.GaugeAlgebra` : the gauge algebra `su(5)`.
- `GeorgiGlashow.GaugeAlgebra.isSemisimple` : the gauge algebra is semisimple.

## iii. Table of contents

- A. The gauge algebra

## iv. References

* H. Georgi and S. L. Glashow, Unity of All Elementary-Particle Forces, Phys. Rev. Lett. 32 (1974),
  438–441, abstract on p. 438 (the gauge group `SU(5)`),
  https://doi.org/10.1103/PhysRevLett.32.438 [ref: georgi_glashow_1974]
* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `su(5)` is one of the unification algebras for one generation of fermions,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]

-/

@[expose] public section

namespace GeorgiGlashow

/-!

## A. The gauge algebra

-/

/-- The gauge algebra `su(5)` of the Georgi–Glashow model, the Lie algebra of the gauge group
  `SU(5)`. Its elements are the traceless hermitian `5 × 5` matrices. The model is due to Georgi
  and Glashow (1974). -/
abbrev GaugeAlgebra : Type := SULieAlgebra 5 ℂ

/-- The Georgi–Glashow gauge algebra `su(5)` is semisimple. -/
lemma GaugeAlgebra.isSemisimple : LieAlgebra.IsSemisimple ℝ GaugeAlgebra := inferInstance

end GeorgiGlashow
