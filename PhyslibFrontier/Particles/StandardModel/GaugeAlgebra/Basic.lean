/-
Copyright (c) 2026 Physlib Frontier Contributors. All rights reserved.
Released under Apache 2.0 license.
Authors: Physlib Frontier Contributors
-/
module

public import Mathlib.Algebra.Lie.Prod
public import Physlib.Mathematics.Groups.SpecialUnitary.LieAlgebra.Basic
public import PhyslibFrontier.Mathematics.Groups.U1LieAlgebra
/-!

# The gauge algebra of the Standard Model

## i. Overview

The gauge group of the Standard Model is `SU(3) × SU(2) × U(1)`, `GaugeGroupI` in Physlib. Its
Lie algebra, the gauge algebra, is `su(3) ⊕ su(2) ⊕ u(1)`: the gluon, weak-isospin and hypercharge
generators.

We use the hermitian presentation physicists use, as in `SULieAlgebra` and `U1LieAlgebra`: a
generator `T` gives the group elements `exp(i θ T)`. The `su(3)` and `su(2)` factors are the
traceless hermitian matrices, with bracket `⁅x, y⁆ = i (x y - y x)`. The `u(1)` factor is the real
line, with zero bracket because `U(1)` is abelian. Its element `1` is the hypercharge generator.

## ii. Key results

- `GaugeAlgebra` : the gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` of the Standard Model.

## iii. Table of contents

- A. The gauge algebra

## iv. References

* None.

-/

@[expose] public section

namespace StandardModel

/-!

## A. The gauge algebra

-/

/-- The gauge algebra `su(3) ⊕ su(2) ⊕ u(1)` of the Standard Model, the Lie algebra of the gauge
  group `SU(3) × SU(2) × U(1)`: traceless hermitian `3 × 3` and `2 × 2` matrices for the gluons and
  the weak isospin, and a real number for the hypercharge. -/
abbrev GaugeAlgebra : Type := SULieAlgebra 3 ℂ × SULieAlgebra 2 ℂ × U1LieAlgebra

end StandardModel
