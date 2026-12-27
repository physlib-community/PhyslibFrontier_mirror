/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import PhyslibFrontier.Mathematics.Groups.SpecialOrthogonal.LieAlgebra.IsSemisimple
/-!

# The gauge algebra of the Spin(10) model

## i. Overview

The Spin(10) model, often called the `SO(10)` model, unifies the gauge interactions of the Standard
Model in the single gauge group `Spin(10)`. Its gauge algebra is `so(10)`, in the hermitian
presentation of `SOLieAlgebra`. It is semisimple.

## ii. Key results

- `Spin10Model.GaugeAlgebra` : the gauge algebra `so(10)`.
- `Spin10Model.GaugeAlgebra.isSemisimple` : the gauge algebra is semisimple.

## iii. Table of contents

- A. The gauge algebra

## iv. References

* B. C. Allanach, B. Gripaios and J. Tooby-Smith, Floccinaucinihilipilification: Semisimple
  extensions of the Standard Model gauge algebra, Phys. Rev. D 104 (2021) 035035, page 1, where
  `so(10)` is one of the unification algebras for one generation of fermions,
  https://arxiv.org/pdf/2104.14555v3#page=1 [ref: allanach_2021_semisimple]
* J. C. Baez and J. Huerta, The Algebra of Grand Unified Theories, Section 3.2 (the `Spin(10)`
  model),
  https://ar5iv.labs.arxiv.org/html/0904.1556#S3.SS2. [ref: baez_guts_notes]

-/

@[expose] public section

namespace Spin10Model

/-!

## A. The gauge algebra

-/

/-- The gauge algebra `so(10)` of the Spin(10) model. -/
abbrev GaugeAlgebra : Type := SOLieAlgebra 10

/-- The gauge algebra `so(10)` is semisimple. -/
lemma GaugeAlgebra.isSemisimple : LieAlgebra.IsSemisimple ℝ GaugeAlgebra := inferInstance

end Spin10Model
